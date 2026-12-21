module
import Six.TableDefs
meta import Six.TableDefs

/-!
Emit the certified-bound expressions for comparison against a direct
integer implementation. No theorem imports this executable.
The regular import supplies definitions for elaboration. The meta import
loads their executable code for the Lean interpreter.
-/

open Six

public def main : IO Unit := do
  for n in [4:120] do
    for k in [2:n+1] do
      IO.println s!"{n} {k} {digits} {topN n k false} {topN n k true} {moveN n k false} {moveN n k true} {eraseN n k false} {eraseN n k true} {entryOK n k}"
