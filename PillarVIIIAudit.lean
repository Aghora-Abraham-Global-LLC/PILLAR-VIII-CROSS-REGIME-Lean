import Lean
open Lean

private partial def collectAxiomsCustom (env : Environment) (n : Name)
    (visited : NameSet) (axioms : NameSet) : NameSet × NameSet :=
  if visited.contains n then (visited, axioms)
  else
    let visited := visited.insert n
    let axioms := if n == `Quot.sound then axioms.insert n else axioms
    match env.find? n with
    | none => (visited, axioms)
    | some ci =>
      match ci with
      | .axiomInfo _ => (visited, axioms.insert n)
      | .defnInfo v =>
        let (visited, axioms) := v.type.getUsedConstants.foldl
          (fun (vis, ax) c => collectAxiomsCustom env c vis ax) (visited, axioms)
        v.value.getUsedConstants.foldl
          (fun (vis, ax) c => collectAxiomsCustom env c vis ax) (visited, axioms)
      | .thmInfo v =>
        let (visited, axioms) := v.type.getUsedConstants.foldl
          (fun (vis, ax) c => collectAxiomsCustom env c vis ax) (visited, axioms)
        v.value.getUsedConstants.foldl
          (fun (vis, ax) c => collectAxiomsCustom env c vis ax) (visited, axioms)
      | .opaqueInfo v =>
        let (visited, axioms) := v.type.getUsedConstants.foldl
          (fun (vis, ax) c => collectAxiomsCustom env c vis ax) (visited, axioms)
        v.value.getUsedConstants.foldl
          (fun (vis, ax) c => collectAxiomsCustom env c vis ax) (visited, axioms)
      | _ => (visited, axioms)

private def auditPrefix (env : Environment) (pfx : String) : IO (String × Nat) := do
  let allowed : List Name := [`propext, `Quot.sound]
  let thms := env.constants.fold (init := ([] : List Name)) fun acc n ci =>
    match ci with
    | .thmInfo _ => if n.toString.startsWith pfx && !n.isInternal then n :: acc else acc
    | _ => acc
  let mut bad := 0
  let mut n0 := 0
  let mut nP := 0
  let mut nQ := 0
  let mut nPQ := 0
  for n in thms do
    let (_, axSet) := collectAxiomsCustom env n {} {}
    let axs := axSet.toList
    let mut ok := true
    for a in axs do
      if !allowed.contains a then
        bad := bad + 1
        ok := false
        IO.println ("BAD " ++ toString n ++ ": " ++ toString a)
    if ok then
      match (axs.contains `propext, axs.contains `Quot.sound) with
      | (false, false) => n0 := n0 + 1
      | (true, false) => nP := nP + 1
      | (false, true) => nQ := nQ + 1
      | (true, true) => nPQ := nPQ + 1
  let j := "{\"theorems\":" ++ toString thms.length
    ++ ",\"none\":" ++ toString n0
    ++ ",\"propext\":" ++ toString nP
    ++ ",\"quot_sound\":" ++ toString nQ
    ++ ",\"propext_quot\":" ++ toString nPQ
    ++ ",\"bad_axioms\":" ++ toString bad ++ "}"
  return (j, bad)

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PillarVIII }, { module := `PillarVIIIExt }] {}
  let (jc, bc) ← auditPrefix env "PillarVIII."
  let (je, be) ← auditPrefix env "PillarVIIIExt."
  let bad := bc + be
  let st := if bad == 0 then "KERNEL_ONLY" else "FAIL"
  let out := "{\"core\":" ++ jc ++ ",\"ext\":" ++ je ++ ",\"status\":\"" ++ st ++ "\"}"
  IO.FS.writeFile "generated/lean-audit.json" (out ++ "\n")
  IO.println out
  if bad != 0 then IO.Process.exit 1