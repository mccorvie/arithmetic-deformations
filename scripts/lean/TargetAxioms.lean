import Lean
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main}] {}
  for arg in args do
    let n := arg.toName
    unless env.contains n do throw (IO.userError s!"Missing target {arg}")
    let axs ← Core.CoreM.toIO (collectAxioms n) {fileName := "", fileMap := default} {env}
    IO.println (toJson (arg, axs.1.map toString)).compress
