import SpecOnly
import EFX

/-- Consume the original theorem only after compiling the encoding check. -/
theorem EFXXCheck.paper_verified : EFXXCheck.paper :=
  EFXXCheck.statement_iff.mp EFX.monotone_four

#print axioms EFX.monotone_four
#print axioms EFXXCheck.paper_verified
#print axioms EFX.Seven.lemma_three
#print axioms EFX.Seven.finish_second
#print axioms EFX.Seven.seven_complete

/-!
Audit the imported project declarations, including generated auxiliaries.
No part of the proof imports this file.
-/
open Lean
set_option maxHeartbeats 7500000

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut mods : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut project : NameSet := {}
  for mod in env.header.moduleNames do
    if (`EFX).isPrefixOf mod then
      let some index := env.getModuleIdx? mod | throwError "Missing module {mod}"
      mods := mods + 1
      for name in env.header.moduleData[index.toNat]!.constNames do
        let some ci := env.find? name | throwError "Unknown declaration {name}"
        project := project.insert name
        decls := decls + 1
        match ci with
        | .axiomInfo _ => throwError "New project axiom {name}"
        | .thmInfo _ => thms := thms + 1
        | _ => pure ()
        for ax in (← collectAxioms name) do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} at {name}"
  unless mods == 29 do
    throwError "Unexpected module count {mods}"
  logInfo m!"Project modules: {mods}. Declarations: {decls}. Theorems including generated auxiliaries: {thms}."
  logInfo "No new axioms. All axiom dependencies are in the standard three-element allowlist."
  -- Trace which EFX declarations the main theorem actually refers to.
  let mut todo := #[``EFX.monotone_four]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name || !project.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throwError "Missing declaration {name}"
    todo := todo ++ ci.type.getUsedConstants
    if let some proof := ci.value? (allowOpaque := true) then
      todo := todo ++ proof.getUsedConstants
  for name in #[``EFX.monotone_four, ``EFX.monotone_four_real,
      ``EFX.reduce, ``EFX.board, ``EFX.Board.absurdBoard, ``EFX.Board.selected,
      ``EFX.companionsMeet, ``EFX.Board.Mate.live, ``EFX.Board.starHits,
      ``EFX.Board.blockedSide, ``EFX.Board.impossibleSide, ``EFX.Board.Single.addEither,
      ``EFX.Board.Pair.addEither, ``EFX.Board.Pair.starExtension,
      ``EFX.Board.triangle, ``EFX.Board.Tri.one, ``EFX.Board.Tri.finish] do
    unless seen.contains name do throwError "Missing from main dependency chain: {name}"
    logInfo m!"Reached {name}"
  for name in #[`EFX.Board.firstColor, `EFX.Board.bottleneck, `EFX.Board.liveIf,
      `EFX.switchStop, `EFX.Board.insertOrSwap, `EFX.Board.grow, `EFX.Board.close] do
    if env.contains name then throwError "Old helper is still present: {name}"
  logInfo "The old insertion and bottleneck helpers are absent."

  -- The paper's stronger claim has its own proof from the seven-good inputs.
  let mut queueSeven := #[``EFX.Seven.seven_complete, ``EFX.Seven.lemma_three]
  let mut seenSeven : NameSet := {}
  while !queueSeven.isEmpty do
    let name := queueSeven.back!
    queueSeven := queueSeven.pop
    if seenSeven.contains name || !project.contains name then continue
    seenSeven := seenSeven.insert name
    let some ci := env.find? name | throwError "Missing declaration {name}"
    queueSeven := queueSeven ++ ci.type.getUsedConstants
    if let some proof := ci.value? (allowOpaque := true) then
      queueSeven := queueSeven ++ proof.getUsedConstants
  for name in #[``EFX.Seven.lemma_three, ``EFX.Seven.start_of_agents, ``EFX.Seven.pair_count,
      ``EFX.Seven.seven_complete, ``EFX.Seven.seven_goods, ``EFX.Seven.finish_second,
      ``EFX.Seven.refine_preferences, ``EFX.Board.absurdBoard, ``EFX.Board.blocked,
      ``EFX.Board.triangle, ``EFX.Board.Tri.finish] do
    unless seenSeven.contains name do throwError "Missing from Lemma 3 dependency chain: {name}"
    logInfo m!"Lemma 3 and completion reach {name}"
  for name in #[``EFX.monotone_four, ``EFX.monotone_four_real, ``EFX.board] do
    if seenSeven.contains name then throwError "Unexpected global hypothesis in local proof: {name}"
  logInfo "The local result does not invoke the global existence theorem."
