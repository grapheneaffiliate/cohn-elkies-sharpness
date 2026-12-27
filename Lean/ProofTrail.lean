import Lean.CoreM
import Lean.Util.FoldConsts

/-! Traverse the actual constants in the types and proof terms exported by Lean. -/
open Lean
set_option autoImplicit false
set_option maxHeartbeats 800000

def traceModuleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!.toString
  | none => "(unknown)"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let config :: roots := args | throw <| IO.userError "supply module inventory and endpoints"
  if roots.isEmpty then throw <| IO.userError "empty endpoint list"
  let mut selected : NameSet := {}
  for line in (← IO.FS.lines config) do
    selected := selected.insert line.toName
  let env ← importModules #[{module := `AllProofs}] {}
  let mut queued := roots.map fun s => s.toName
  for owner in env.header.moduleNames, md in env.header.moduleData do
    if selected.contains owner then
      let mut count := 0
      for info in md.constants do
        match info with
        | .axiomInfo _ => throw <| IO.userError s!"unproved local assumption {info.name}"
        | .thmInfo original =>
          let some (.thmInfo imported) := env.find? info.name
            | throw <| IO.userError s!"missing theorem {info.name}"
          if original.levelParams != imported.levelParams || original.type != imported.type then
            throw <| IO.userError s!"different types of theorem {info.name}"
          if original.value != imported.value then
            -- The equation compiler creates two private names for the same auxiliary definition.
            -- Require both actual definitions and both actual proofs after renaming to agree.
            unless info.name.toString == "SpherePacking.Dim24.Ineq2PsiSnum.powZ.eq_def" do
              throw <| IO.userError s!"different terms of theorem {info.name}"
            let suffix := ".powZ.match_1.splitter"
            let [left] := original.value.getUsedConstantsAsSet.toList.filter (·.toString.endsWith suffix)
              | throw <| IO.userError "expected one local splitter"
            let [right] := imported.value.getUsedConstantsAsSet.toList.filter (·.toString.endsWith suffix)
              | throw <| IO.userError "expected one imported splitter"
            let some (.defnInfo a) := env.find? left | throw <| IO.userError "missing local splitter"
            let some (.defnInfo b) := env.find? right | throw <| IO.userError "missing imported splitter"
            if a.levelParams != b.levelParams || a.type != b.type || a.value != b.value then
              throw <| IO.userError "different definitions of private splitters"
            let renamed := original.value.replace fun expr =>
              match expr with
              | .const n us => if n == left then some (.const right us) else none
              | _ => none
            if renamed != imported.value then
              throw <| IO.userError "different proof terms after private renaming"
            queued := left :: right :: queued
            IO.println (String.intercalate "\t" ["RENAME",info.name.toString,left.toString,right.toString])
          let canonical := traceModuleOf env info.name
          if canonical != owner.toString then
            IO.println (String.intercalate "\t" ["SHARED", owner.toString, info.name.toString, canonical])
          queued := info.name :: queued
          count := count + 1
        | _ => pure ()
      IO.println (String.intercalate "\t" ["MODULE", owner.toString, toString count])
  let mut visited : NameSet := {}
  while !queued.isEmpty do
    let name := queued.head!
    queued := queued.tail!
    if visited.contains name then continue
    visited := visited.insert name
    let some data := env.find? name | throw <| IO.userError s!"missing {name}"
    if data.isUnsafe then throw <| IO.userError s!"nonlogical constant {name}"
    let owner := traceModuleOf env name
    let deps := data.getUsedConstantsAsSet.toList
    let mode := match data with
      | .axiomInfo _ => "AX"
      | .thmInfo _ => "TH"
      | _ => "DC"
    IO.println (String.intercalate "\t" ([mode, owner, name.toString] ++ deps.map Name.toString))
    queued := deps ++ queued
  IO.println s!"VISITED\t{visited.size}"

#print axioms traceModuleOf
#print axioms main
