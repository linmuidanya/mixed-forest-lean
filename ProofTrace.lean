import MixedForest

/-!
A proof-term index for the manuscript theorem. This reporting script runs after
compilation. The axiom and source coverage checks in Check.lean and the kernel
replay are separate. No proof imports this file.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := ``MixedForest.antiRamsey_mixed
  let mut seen : NameSet := {}
  let mut work := #[root]
  let mut lines : Array String := #[]
  let mut mods : NameSet := {}
  let mut i := 0
  let mut mix := 0
  let mut even := 0
  while i < work.size do
    let c := work[i]!
    i := i + 1
    if seen.contains c then continue
    seen := seen.insert c
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    -- The Lean distribution cannot refer back to these two packages.
    unless (`MixedForest).isPrefixOf m || (`EvenForest).isPrefixOf m do continue
    let some info := env.find? c | throwError "Declaration not found: {c}"
    if info.isAxiom then throwError "Project axiom: {c}"
    if (`MixedForest).isPrefixOf m then mix := mix + 1 else even := even + 1
    mods := mods.insert m
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
      | .axiomInfo _ => "axiom"
    lines := lines.push s!"{m}\t{kind}\t{c}"
    for parent in info.getUsedConstantsAsSet do
      unless seen.contains parent do work := work.push parent
  for name in [``MixedForest.mixedClassification, ``MixedForest.roofExclusion,
      ``MixedForest.classification_lower, ``EvenForest.antiRamsey,
      ``EvenForest.HasRainbowCopy, ``EvenForest.UsesColors] do
    unless seen.contains name do throwError "Expected dependency missing: {name}"
  IO.println s!"# Root {root}"
  IO.println s!"# MixedForest {mix}, EvenForest {even}, modules {mods.toList.length}"
  IO.println "module\tkind\tdeclaration"
  for line in lines.qsort (· < ·) do IO.println line
