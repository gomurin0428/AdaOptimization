"""One round: load.py WHAT LIBRARY. WHAT: "one" (this process loads the
library and ends), "pool" (three spawned pool processes do), "both" (they also
run HiGHS), "solve" (they also solve a problem with the library)."""

import concurrent.futures
import ctypes
import faulthandler
import multiprocessing
import os
import sys

faulthandler.dump_traceback_later(15, file=sys.__stderr__)
LOADED = []


def work(job):
    what, path = job
    LOADED.append(ctypes.CDLL(path))
    if what == "both":
        import case
        case.solve(False)
    return os.getpid()


def main():
    what, path = sys.argv[1:]
    if what == "one":
        work((what, path))
    else:
        with concurrent.futures.ProcessPoolExecutor(
                3, mp_context=multiprocessing.get_context("spawn")) as pool:
            print(list(pool.map(work, [(what, path)] * 6)), flush=True)
    print("end", flush=True)


if __name__ == "__main__":
    main()
