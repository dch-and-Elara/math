import Lean.CoreM
import Lean.Replay

open Lean

/- Kernel replay of the project's legacy-format .olean files, given the module
   list of CheckAll.lean in import order. Only external libraries are imported into
   the starting environment. No project declaration is assumed there. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [listFile] := args | throw <| IO.userError "expected one module list"
  let names := ((← IO.FS.lines listFile).filter (· != "")).map String.toName
  let all : NameSet := names.foldl (fun s n => s.insert n) {}
  unless !names.isEmpty && all.contains `Article do
    throw <| IO.userError "missing project root"
  let mut seen : NameSet := {}
  let mut external : NameSet := {}
  let mut modules : Array (Name × ModuleData) := #[]
  for name in names do
    if seen.contains name then throw <| IO.userError s!"duplicate {name}"
    let file ← findOLean name
    let parts ← readModuleDataParts #[file]
    let some (md, _) := parts[0]? | throw <| IO.userError s!"cannot read {name}"
    if md.isModule || md.constNames.size != md.constants.size then
      throw <| IO.userError s!"unexpected module format {name}"
    for imp in md.imports do
      if all.contains imp.module then
        unless seen.contains imp.module do
          throw <| IO.userError s!"{name} needs {imp.module} first"
      else
        external := external.insert imp.module
    modules := modules.push (name, md)
    seen := seen.insert name
  let imports := external.toList.toArray.map fun m => ({module := m} : Import)
  let base ← importModules imports {}
  for n in base.header.moduleNames do
    if all.contains n then throw <| IO.userError s!"unexpected project import {n}"
  IO.println s!"EXTERNAL {base.header.moduleNames.size} modules"
  let mut env := base.toKernelEnv
  let mut count := 0
  let mut generated := 0
  let mut repeated := 0
  for (name, md) in modules do
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for n in md.constNames, c in md.constants do
      -- Kernel.Environment.replay does not replay executable companions.
      -- Report each one, so proof declarations and their executable versions
      -- are counted separately and the caller can check the names.
      if c.isUnsafe || c.isPartial then
        IO.println s!"COMPILER COMPANION {name} {n}"
        generated := generated + 1
        continue
      if c.isAxiom || n != c.name then
        throw <| IO.userError s!"unsupported declaration {n} in {name} {c.isUnsafe} {c.isPartial} {c.isAxiom}"
      if cs.contains n then throw <| IO.userError s!"repeated declaration {n} in {name}"
      if let some old := env.find? n then
        match old, c with
        | .thmInfo a, .thmInfo b =>
          unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
            throw <| IO.userError s!"inconsistent theorem {n}"
          repeated := repeated + 1
          IO.println s!"DUPLICATE {name} {n} same_proof={a.value == b.value}"
        | _, _ => throw <| IO.userError s!"unexpected duplicate {n}"
      cs := cs.insert n c
    env ← env.replay cs
    for (n,c) in cs do
      if let .thmInfo t := c then
        if let some (.thmInfo old) := env.find? n then
          unless old.value == t.value do
            throw <| IO.userError s!"different theorem proof for {n} in {name}"
      unless (env.find? n).isSome do throw <| IO.userError s!"missing {n} after replay"
    count := count + cs.size
    IO.println s!"REPLAYED {name} {cs.size}"
    (← IO.getStdout).flush
  IO.println s!"DISTINCT {count-repeated} REPEATED {repeated}"
  IO.println s!"GENERATED {generated} executable companions"
  IO.println s!"KERNEL REPLAY FINISHED {modules.size} modules {count} declarations"
