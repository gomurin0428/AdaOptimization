"""One round: case.py WORKER CHILD, each "highs", "none" or (CHILD) "absent".

Three pool processes (spawned) each do two jobs. WORKER says what a pool
process itself runs; CHILD says what the daemon process runs that each pool
process starts, as tests/differential/oracle.py does. Then everything ends.
"""

import concurrent.futures
import faulthandler
import multiprocessing
import sys

PIPE = None


def watch():
    faulthandler.dump_traceback_later(20, file=sys.__stderr__)


def solve(quadratic):
    import numpy as np
    from highspy import _core as core
    lp = core.HighsLp()
    lp.num_col_, lp.num_row_ = 3, 2
    lp.sense_ = core.ObjSense.kMinimize
    lp.col_cost_ = np.array([1.0, -2.0, 1.0])
    lp.col_lower_ = np.zeros(3)
    lp.col_upper_ = np.full(3, 10.0)
    lp.row_lower_ = np.array([1.0, -5.0])
    lp.row_upper_ = np.array([8.0, 5.0])
    lp.a_matrix_.format_ = core.MatrixFormat.kColwise
    lp.a_matrix_.num_col_, lp.a_matrix_.num_row_ = 3, 2
    lp.a_matrix_.start_ = np.array([0, 2, 4, 6], dtype=np.int32)
    lp.a_matrix_.index_ = np.array([0, 1, 0, 1, 0, 1], dtype=np.int32)
    lp.a_matrix_.value_ = np.array([1.0, 2.0, 3.0, -1.0, 1.0, 1.0])
    if not quadratic:
        lp.integrality_ = [core.HighsVarType.kInteger] * 3
    model = core.HighsModel()
    model.lp_ = lp
    if quadratic:
        model.hessian_.dim_ = 3
        model.hessian_.format_ = core.HessianFormat.kTriangular
        model.hessian_.start_ = np.array([0, 1, 2, 3], dtype=np.int32)
        model.hessian_.index_ = np.array([0, 1, 2], dtype=np.int32)
        model.hessian_.value_ = np.array([2.0, 2.0, 2.0])
    highs = core._Highs()
    highs.setOptionValue("output_flag", False)
    highs.passModel(model)
    highs.run()
    return highs.getObjectiveValue()


def serve(pipe, kind):
    watch()
    while True:
        try:
            pipe.recv()
        except EOFError:
            return
        pipe.send(solve(True) if kind == "highs" else 1.0)


def work(job):
    global PIPE
    number, worker, child = job
    if worker == "highs":
        for _ in range(20):
            solve(False)
    if child != "absent":
        if PIPE is None:
            context = multiprocessing.get_context("spawn")
            PIPE, other = context.Pipe()
            context.Process(target=serve, args=(other, child),
                            daemon=True).start()
            other.close()
        for _ in range(20):
            PIPE.send(number)
            PIPE.recv()
    return number


def main():
    watch()
    worker, child = sys.argv[1:]
    with concurrent.futures.ProcessPoolExecutor(
            3, mp_context=multiprocessing.get_context("spawn"),
            initializer=watch) as pool:
        print(list(pool.map(work, [(n, worker, child) for n in range(6)])),
              flush=True)
    print("end", flush=True)


if __name__ == "__main__":
    main()
