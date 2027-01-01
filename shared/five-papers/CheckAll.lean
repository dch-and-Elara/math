import Article
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
open Lean Elab Command

/- Project modules must all occur in the audited import graph. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let idxFile ← IO.FS.Handle.mk "logs/index.tsv" .write
  idxFile.putStrLn "module\tname\tclass\ttype\tproject dependencies\ttransitive axioms"
  let project : NameSet := env.header.moduleNames.foldl (fun s n =>
    if (`Article).isPrefixOf n || n.toString.startsWith "OddWheel" then s.insert n else s) {}
  let mut expected : NameSet := {}
  if ← System.FilePath.pathExists "PORT.tsv" then
    for line in (← IO.FS.lines "PORT.tsv")[1:] do
      let some n := (line.splitOn "\t").head? | throwError "Bad module list"
      expected := expected.insert n.toName
  let mut cnt := 0
  let mut thms := 0
  let mut seen := 0
  let mut mods := #[]
  for mod in env.header.moduleNames do
    if expected.contains mod || (`Article).isPrefixOf mod then
      expected := expected.erase mod
      let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
      let cs := env.header.moduleData[idx.toNat]!.constants
      let mut localThms := 0
      for c in cs do
        if c.isAxiom then throwError "New axiom {c.name}"
        let axs ← Lean.collectAxioms c.name
        for a in axs do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Unexpected {a} in {mod} / {c.name}"
        if let .thmInfo _ := c then localThms := localThms + 1
        let deps := c.getUsedConstantsAsSet.toList.filter fun n =>
          if let some i := env.getModuleIdxFor? n then
            project.contains env.header.moduleNames[i.toNat]!
          else false
        let kind := match c with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "definition"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | _ => "other"
        let ty ← liftTermElabM do
          let fmt ← Meta.ppExpr c.type
          pure (fmt.pretty 5000)
        let cols := [mod.toString,c.name.toString,kind,ty,
          String.intercalate ", " (deps.map Name.toString),String.intercalate ", " (axs.toList.map Name.toString)]
        idxFile.putStrLn (String.intercalate "\t" (cols.map fun t =>
          ((t.replace "\t" " ").replace "\n" " ").replace "\r" " "))
      IO.println s!"CHECKED {mod} {cs.size} {localThms}"
      mods := mods.push mod.toString
      seen := seen + 1
      cnt := cnt + cs.size
      thms := thms + localThms
  idxFile.flush
  unless expected.isEmpty do throwError "Unreached modules: {expected.toList}"
  unless mods.contains "Article" do throwError "Missing Article"
  IO.FS.writeFile "logs/modules.txt" (String.intercalate "\n" mods.toList ++ "\n")
  IO.println s!"AXIOM AUDIT FINISHED {seen} modules {cnt} declarations {thms} theorems"
