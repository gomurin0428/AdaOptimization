GPRBUILD ?= gprbuild
PYTHON ?= python3
DOTNET ?= dotnet
ADAMUTANT ?= adamutant

# How many random problems of each kind "make diff-test" compares with HiGHS,
# and with how many processes
DIFF_COUNT ?= 200
DIFF_JOBS ?= 4
DIFF_SEED ?= 1

MUTATION_BASE ?= origin/main
# A directory for GNATprove's proof cache (--memcached-server=file:...):
# results of unchanged proof goals are taken from it instead of the provers.
# Empty means no cache. Not on Windows: GNATprove 16.1 and 16.2 lose the answers
# of CVC5 and Z3 there (https://github.com/AdaCore/spark2014/issues/93).
PROOF_CACHE ?=
# The provers' limits for a goal. With the one in steps, a goal stops at the
# same point under any load; the one in seconds is for the goals that need
# much time for few steps.
PROOF_STEPS ?= 1000000
PROOF_TIMEOUT ?= 180
PROOF_JOBS ?= 4
# Source files to prove alone (gnatprove -u); the whole project when empty.
PROOF_UNITS ?=

TEST_GROUPS = contracts certificates flow lp mip qp c_api

.PHONY: all build c-api example test test-build $(TEST_GROUPS:%=test-%) \
	test-fast c-test csharp-test diff-test check footprint prove prove-singly \
	mutation mutation-diff clean

all: build

build:
	$(GPRBUILD) -p -P optimization.gpr

# The shared library with the C API, in build/c-lib. The folder after --db
# has what GPRbuild lacks for a Mac with Apple silicon.
C_GPRBUILD = $(GPRBUILD) -p --db src/c_api/gprconfig
c-api:
	$(C_GPRBUILD) -P optimization_c.gpr

example:
	$(GPRBUILD) -p -P optimization_examples.gpr
	./build/bin/vision_head_assignment
	./build/bin/cutting_stock_1d
	./build/bin/actuator_mpc_step
	./build/bin/orders_by_deadline
	./build/bin/benchmark

# With every contract checked at run time, and then with the switches of the
# library, which leave the time for thousands of random problems. "make -j6
# test" runs the groups at the same time.
test: $(TEST_GROUPS:%=test-%) test-fast

test-build:
	$(GPRBUILD) -p -P optimization_tests.gpr

$(TEST_GROUPS:%=test-%): test-%: test-build
	./build/bin/test_suite $*

test-fast:
	$(GPRBUILD) -p -P optimization_tests.gpr -XADAOPT_CONTRACT_CHECKS=proved
	./build/bin/test_suite_fast

c-test: c-api
	$(C_GPRBUILD) -P optimization_c_tests.gpr
	LD_LIBRARY_PATH=build/c-lib DYLD_LIBRARY_PATH=build/c-lib ./build/bin/test_c_api

csharp-test: c-api
	LD_LIBRARY_PATH=$(CURDIR)/build/c-lib DYLD_LIBRARY_PATH=$(CURDIR)/build/c-lib \
	$(DOTNET) run --project tests/csharp/test_csharp.csproj -c Release

# Random problems, solved here through the C API and by HiGHS. Needs the
# Python packages in tests/differential/requirements.txt.
diff-test: c-api
	$(PYTHON) tests/differential/run_highs_oracle.py \
		--count $(DIFF_COUNT) --seed $(DIFF_SEED) --jobs $(DIFF_JOBS)

# The second build is Ada 2012, as a caller's project is by default: the
# compiler then reads the library's specs, and with -cargs its bodies, in
# that mode, so a unit that uses Ada 2022 has to say so itself.
check: footprint
	$(PYTHON) tests/check_sources.py
	$(GPRBUILD) -p -P optimization.gpr -XADAOPT_CONTRACT_CHECKS=all \
		--subdirs=ada2012 -cargs:Ada -gnatwe -gnat2012
	$(C_GPRBUILD) -P optimization_c.gpr -cargs:Ada -gnatwe
	$(GPRBUILD) -p -P optimization_tests.gpr -cargs:Ada -gnatwe
	$(GPRBUILD) -p -P optimization_tests.gpr -XADAOPT_CONTRACT_CHECKS=proved \
		-cargs:Ada -gnatwe
	$(GPRBUILD) -p -P optimization_examples.gpr -cargs:Ada -gnatwe

# Under the restrictions of tests/embedded.adc: no heap, no secondary stack,
# no recursion and more; then the stack frames and external symbols.
footprint:
	$(GPRBUILD) -p -P optimization.gpr --subdirs=embedded \
		-cargs:Ada -gnatwe -fcallgraph-info=su \
		-gnatec=$(CURDIR)/tests/embedded.adc
	$(PYTHON) tests/check_footprint.py build/obj/embedded

# Always from an empty folder: GNATprove would limit a goal that has changed to
# the steps that it took the last time, and fail. PROOF_CACHE saves the time.
prove:
	@command -v gnatprove >/dev/null 2>&1 || { echo "gnatprove is required"; exit 127; }
	@rm -rf build/proof-obj
	@gnatprove -P proof.gpr --mode=all --level=2 --proof=progressive --report=all \
		--steps=$(PROOF_STEPS) --timeout=$(PROOF_TIMEOUT) \
		--checks-as-errors=on --prover=cvc5,z3,altergo -j$(PROOF_JOBS) \
		$(if $(PROOF_CACHE),--memcached-server=file:$(abspath $(PROOF_CACHE))) \
		$(if $(PROOF_UNITS),-u $(PROOF_UNITS)) \
		> gnatprove.out 2>&1; result=$$?; \
		cat gnatprove.out; exit $$result

# Each subprogram alone, with its steps limit in tests/proof_limits.txt, as the
# proof of a mutant does it.
prove-singly:
	PROOF_CACHE=$(PROOF_CACHE) $(PYTHON) tests/prove_singly.py \
		--jobs $(PROOF_JOBS) $(PROOF_UNITS)

# With PROOF_CACHE, the whole project is proved into the cache first, in both
# ways, so that the proof of each mutant (tests/mutant_prove.py) proves only
# the goals the mutant changes. The undetected mutants are listed, not failed:
# a person judges them.
mutation:
	$(if $(PROOF_CACHE),$(MAKE) prove prove-singly PROOF_CACHE=$(PROOF_CACHE))
	units=$$($(PYTHON) tests/mutation_units.py --all) && \
	ADAOPT_MUTATION_UNITS="$$units" ADAMUTANT=$(ADAMUTANT) \
	PROOF_CACHE=$(if $(PROOF_CACHE),$(abspath $(PROOF_CACHE))) sh tests/adamutant_run.sh
	$(PYTHON) tests/mutation_survivors.py

mutation-diff:
	$(if $(PROOF_CACHE),$(MAKE) prove prove-singly PROOF_CACHE=$(PROOF_CACHE))
	units=$$($(PYTHON) tests/mutation_units.py --since $(MUTATION_BASE)) && \
	ADAOPT_MUTATION_UNITS="$$units" ADAMUTANT=$(ADAMUTANT) \
	PROOF_CACHE=$(if $(PROOF_CACHE),$(abspath $(PROOF_CACHE))) sh tests/adamutant_run.sh --since $(MUTATION_BASE)
	$(PYTHON) tests/mutation_survivors.py

clean:
	rm -rf build
