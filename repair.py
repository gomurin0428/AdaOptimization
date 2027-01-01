"""Adds the suggested repair to HighsCliqueTable::addClique. usage: repair.py FILE"""
import sys
from pathlib import Path

path = Path(sys.argv[1])
text = path.read_text()
old = """  CliqueVar* unfixedend =
      std::remove_if(cliquevars, cliquevars + numcliquevars,
"""
new = """  // processing the new edges above may have fixed columns of this clique. if
  // one of them is fixed to the value of its literal, then all other literals
  // are zero, and the clique without it must not be added as an equality
  for (HighsInt i = 0; i != numcliquevars; ++i) {
    if (!globaldom.isFixedToVal(cliquevars[i].col, cliquevars[i].val)) continue;
    for (HighsInt k = 0; k != numcliquevars; ++k) {
      if (k == i) continue;
      if (!fixCol(globaldom, cliquevars[k])) return;
    }
    processInfeasibleVertices(globaldom);
    return;
  }

"""
assert text.count(old) == 1
path.write_text(text.replace(old, new + old))
