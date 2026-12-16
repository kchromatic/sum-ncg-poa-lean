import NCG
import DegreeDiameter

/-! Independent diagnostic file. Nothing in the proofs imports this module.
A missing headline declaration or any unexpected axiom makes this check fail.
We visit every declaration in the two local module trees, including private
lemmas, definitions and compiler-generated declarations. -/

#print axioms NCG.Statement.finite
#print axioms NCG.Statement.unbounded
#print axioms NCG.Statement.fixedPrice
#print axioms NCG.Statement.nonvacuous
#print axioms NCG.Statement.maximum
#print axioms NCG.Fold.covering
#print axioms NCG.Steering.one_step
#print axioms NCG.Steering.nested
#print axioms NCG.Steering.toward
#print axioms NCG.Steering.away
#print axioms NCG.Steering.joint_choice
#print axioms NCG.Paper.numberOfFlags
#print axioms NCG.Paper.flags
#print axioms NCG.Paper.finite
#print axioms NCG.Paper.sequence
#print axioms NCG.Paper.unbounded
#print axioms NCG.Paper.fixedPrice
#print axioms NCG.Paper.fixedPriceStrict
#print axioms NCG.Paper.growth
#print axioms NCG.Paper.extensions
#print axioms NCG.Budget.Penalty.transfer_strict
#print axioms NCG.Budget.Penalty.uniform
#print axioms NCG.Paper.positiveBudgetFlags
#print axioms NCG.Paper.positiveBudgets
#print axioms NCG.overlap
#print axioms NCG.geometry_exists
#print axioms NCG.Transfer.firstStepsAndBalls
#print axioms NCG.sufficient
#print axioms NCG.starOptimal
#print axioms NCG.centerStar_strict
#print axioms NCG.MathlibGame.strictNE_iff
#print axioms NCG.MathlibGame.poa_eq
#print axioms NCG.PoA_attained
#print axioms NCG.copying_gain
#print axioms NCG.balancedPayerProfile

-- Added for the revised manuscript.
#print axioms NCG.Statement.joint
#print axioms NCG.Paper.positiveBudgetsWithMargin
#print axioms NCG.Paper.flagsWithMargin
#print axioms NCG.Paper.sharpFlags
#print axioms NCG.Transfer.log_bound_sharp
#print axioms NCG.Transfer.ball_eq_endpoints
#print axioms NCG.Transfer.private_eq_exclusive
#print axioms NCG.Incidence.trace_back_toward
#print axioms NCG.Incidence.trace_back_away
#print axioms NCG.Incidence.common_line
#print axioms NCG.Incidence.reach_iff
#print axioms NCG.Incidence.covering
#print axioms NCG.Incidence.overlap
#print axioms NCG.Fold.number_of_folded_first_steps
#print axioms NCG.Fold.exclusive_iff_forcedRanks
#print axioms NCG.Fold.card_extensions
#print axioms NCG.Fold.card_forcedRanks
#print axioms NCG.Fold.card_exclusive
#print axioms NCG.sufficientWithMargin
#print axioms NCG.prices_of_payers
#print axioms NCG.margin_of_payers
#print axioms NCG.uniformMargin_of_payers
#print axioms NCG.Deterministic.assign_spec
#print axioms NCG.Deterministic.distanceTable_eq
#print axioms NCG.Deterministic.buildDistanceTable_size
#print axioms NCG.Budget.findPiece_spec
#print axioms NCG.Budget.pieceTable_spec
#print axioms NCG.Deterministic.product_bits
#print axioms NCG.Deterministic.total_bits
#print axioms NCG.Deterministic.orient_load
#print axioms NCG.Deterministic.run_updates

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut theoremCount : Nat := 0
  let mut modules : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`NCG).isPrefixOf m || (`DegreeDiameter).isPrefixOf m do continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    for c in data.constNames do
      let some info := env.find? c | throwError "could not find imported declaration {c}"
      if info.isAxiom then throwError "local axiom {c}"
      if info.isUnsafe then throwError "unsafe declaration {c}"
      let axs ← collectAxioms c
      for a in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unexpected axiom {a} in {c}"
      count := count + 1
      if info.isTheorem then theoremCount := theoremCount + 1
  unless count > 0 ∧ theoremCount > 0 ∧ modules > 0 do
    throwError "the project audit was empty"
  logInfo m!"Checked {count} local declarations ({theoremCount} theorem declarations) from {modules} modules."
  logInfo "Transitive axiom allowlist passed. No local axioms or unsafe declarations."

/- Inspect referenced constants in the compiled proofs as well as their axiom
sets. Each listed result should actually use the new intermediate theorems.
Older proofs are still available for independent comparison. -/
open Lean in
run_cmd do
  let env ← getEnv
  for root in #[`NCG.Statement.finite, `NCG.Statement.unbounded, `NCG.Paper.sequence,
      `NCG.Statement.fixedPrice, `NCG.Paper.fixedPriceStrict, `NCG.Paper.growth,
      `NCG.Paper.positiveBudgets, `NCG.Statement.joint] do
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[root]
    let mut count : Nat := 0
    while let some c := todo.back? do
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some i := env.getModuleIdxFor? c | continue
      let m := env.header.moduleNames[i.toNat]!
      unless (`NCG).isPrefixOf m || (`DegreeDiameter).isPrefixOf m do continue
      count := count + 1
      let some info := env.find? c | throwError "could not find {c}"
      for d in info.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
    for c in #[`NCG.Incidence.trace_back_toward, `NCG.Incidence.trace_back_away,
        `NCG.Incidence.common_line, `NCG.Incidence.covering, `NCG.Incidence.reach_iff,
        `NCG.Incidence.overlap, `NCG.Fold.card_exclusive, `NCG.Fold.card_forcedRanks,
        `NCG.Fold.card_extensions, `NCG.Transfer.sharpBounds, `NCG.Transfer.log_bound_sharp,
        `NCG.Transfer.private_eq_exclusive, `NCG.Transfer.ball_eq_endpoints,
        `NCG.Deterministic.assign_spec, `NCG.Deterministic.orient_load,
        `NCG.Budget.findPiece_spec, `NCG.Deterministic.distanceTable_eq,
        `NCG.uniformMargin_of_payers, `NCG.UniformMargin.strictNE] do
      unless seen.contains c do throwError "{root} missing dependency {c}"
    for c in #[`NCG.Fold.cover, `NCG.Fold.move, `NCG.Fold.card_lower,
        `NCG.Fold.geometry_of_overlap, `NCG.overlap, `NCG.transfer,
        `NCG.payerProfile, `NCG.balancedPayerProfile, `NCG.finiteConstructionByAveraging,
        `DegreeDiameter.halvedFlagGraph_ediam_le] do
      if seen.contains c then throwError "{root} uses previous proof via {c}"
    logInfo m!"Proof path passed for {root} ({count} local dependencies)."
