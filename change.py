"""change.py FILE: adds the condition of commit 71828dce3e08 of GCC to sem_ch6.adb."""
import sys
from pathlib import Path

OLD = """\
        and then Comes_From_Source (Body_Id)
      then
         Expander_Active := False;
"""
NEW = """\
        and then Comes_From_Source (Body_Id)
        and then not (Nkind (N) = N_Subprogram_Body
                        and then Was_Expression_Function (N))
      then
         Expander_Active := False;
"""
file = Path(sys.argv[1])
text = file.read_bytes().decode("latin-1")
assert text.count(OLD) == 1
file.write_bytes(text.replace(OLD, NEW).encode("latin-1"))
