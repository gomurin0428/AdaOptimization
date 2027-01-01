"""Prints the cliques with a literal that is fixed to 1. usage: trace.py FILE"""
import sys
from pathlib import Path

path = Path(sys.argv[1])
text = path.read_text()
old = """  CliqueVar* unfixedend =
      std::remove_if(cliquevars, cliquevars + numcliquevars,
"""
new = """  {
    bool any = false;
    for (HighsInt i = 0; i != numcliquevars; ++i)
      any = any || globaldom.isFixedToVal(cliquevars[i].col, cliquevars[i].val);
    if (any) {
      printf("TRACE addClique, equality = %d:", int(equality));
      for (HighsInt i = 0; i != numcliquevars; ++i)
        printf(" %sx%d %s;", cliquevars[i].val ? "" : "not ",
               int(mipsolver.mipdata_->postSolveStack.getOrigColIndex(
                   cliquevars[i].col)) + 1,
               !globaldom.isFixed(cliquevars[i].col) ? "free"
               : globaldom.isFixedToVal(cliquevars[i].col, cliquevars[i].val)
                   ? "FIXED TO 1"
                   : "fixed to 0");
      printf("\\n");
    }
  }

"""
assert text.count(old) == 1
text = text.replace(old, new + old)
old = """      if (!globaldom.isFixed(static_cast<HighsInt>(cliqueentries[i].col))) {
        fixCol(globaldom, cliqueentries[i].complement(), false);
"""
new = """      if (!globaldom.isFixed(static_cast<HighsInt>(cliqueentries[i].col))) {
        printf("TRACE fixLastActiveAndRemove fixes the last literal to 1\\n");
        fixCol(globaldom, cliqueentries[i].complement(), false);
"""
assert text.count(old) == 1
text = text.replace(old, new)
old = """                 cliqueentries[i].val) {
        globaldom.markInfeasible();
"""
assert text.count(old) == 1
path.write_text(text.replace(old, old.replace("        globaldom", '''        printf("TRACE fixLastActiveAndRemove: the last literal is 0, infeasible\\n");
        globaldom''')))
