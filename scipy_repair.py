"""Puts the change of HiGHS pull request 3276 into the HiGHS that SciPy 1.17
and 1.18 bundle, where the last lines of the function differ a little.
usage: scipy_repair.py HPresolve.cpp"""
import sys
from pathlib import Path

path = Path(sys.argv[1])
text = path.read_text()
old = """  // round and update bounds
  changeColLower(col, model->col_lower_[col]);
  changeColUpper(col, model->col_upper_[col]);
  return StatusResult(true);
}
"""
new = """  // Potentially strengthen existing bound using implied bounds
  // If not done then there may be a stronger fractional
  // implied bound for a non-continuous column, which causes
  // errors in rules downstream that assume integrality.
  // changeColLower and changeColUpper will perform rounding
  double newLower = model->col_lower_[col];
  double newUpper = model->col_upper_[col];
  if (implColLower[col] > newLower + primal_feastol)
    newLower = implColLower[col];
  if (implColUpper[col] < newUpper - primal_feastol)
    newUpper = implColUpper[col];
  // round and update bounds
  changeColLower(col, newLower);
  changeColUpper(col, newUpper);
  return StatusResult(true);
}
"""
assert text.count(old) == 1
path.write_text(text.replace(old, new))
