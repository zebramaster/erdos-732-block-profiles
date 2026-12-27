import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/- Standalone validation tool. As in LeanChecker, load module data without
   executing it. All local modules share one fresh kernel environment.
   As in Lean 4.33.1's leanchecker.lean, use the most private module part. -/
open Lean

/- Traverse theorem dependencies in the replayed kernel environment, independently
   of the #print output and the imported axiom summaries. Include helper theorems. -/
private def audit (env : Kernel.Environment) (roots : Array Name) : IO Unit := do
  let mut work := roots
  let mut seen : Std.HashSet Name := {}
  let mut axs : NameSet := {}
  while let some name := work.back? do
    work := work.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throw <| IO.userError s!"Missing dependency: {name}"
    if let .axiomInfo _ := ci then
      unless name == `propext || name == `Classical.choice || name == `Quot.sound do
        throw <| IO.userError s!"Unexpected axiom: {name}"
      axs := axs.insert name
    for n in ci.getUsedConstantsAsSet do
      unless seen.contains n do work := work.push n
  IO.println s!"PASS transitive axiom audit of {roots.size} local theorems ({seen.size} reachable declarations): {axs.toList}"

def main (modules : List String) : IO Unit := do
  if modules.isEmpty then throw <| IO.userError "Pass module names to replay"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for m in modules do
    let path ← findOLean m.toName
    let server := OLeanLevel.server.adjustFileName path
    let priv := OLeanLevel.private.adjustFileName path
    let files := if ← server.pathExists then #[path, server, priv] else #[path]
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw <| IO.userError "No module data"
    if data.isModule && parts.size != 3 then
      throw <| IO.userError s!"Missing private part of {m}"
    unless data.constNames.size == data.constants.size do
      throw <| IO.userError s!"Inconsistent module data in {m}"
    for n in data.constNames, ci in data.constants do
      unless n == ci.name do throw <| IO.userError s!"Name mismatch for {n}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom: {n}"
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unexpected unsafe or partial declaration: {n}"
      if let some prev := decls[n]? then
        match prev, ci with
        | .thmInfo x, .thmInfo y =>
          unless x.type == y.type && x.levelParams == y.levelParams && x.value == y.value &&
              x.all == y.all do
            throw <| IO.userError s!"Inconsistent declaration: {n}"
        | _, _ => throw <| IO.userError s!"Duplicate other than theorem: {n}"
        IO.println s!"Shared identical declaration {n}"
      decls := decls.insert n ci
    IO.println s!"Read {m}: {data.constNames.size} declarations"
  let imports : Array Import := #[{module := `Mathlib}, {module := `Batteries.Tactic.Lemma}]
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  let checked ← env.replay decls
  let mut roots := #[]
  for (n,ci) in decls do
    let some actual := checked.toKernelEnv.find? n
      | throw <| IO.userError s!"Missing after replay: {n}"
    unless ci.type == actual.type do throw <| IO.userError s!"Changed type: {n}"
    if let .thmInfo _ := ci then roots := roots.push n
  if roots.isEmpty then throw <| IO.userError "Missing local theorems"
  audit checked.toKernelEnv roots
  IO.println s!"PASS combined kernel replay of {decls.size} declarations over Mathlib and Batteries.Tactic.Lemma"
