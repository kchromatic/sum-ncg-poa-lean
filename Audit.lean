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
#print axioms NCG.balancedBuyerProfile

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
#print axioms NCG.prices_of_buyers
#print axioms NCG.margin_of_buyers
#print axioms NCG.uniformMargin_of_buyers
#print axioms NCG.Deterministic.assign_spec
#print axioms NCG.Deterministic.distanceTable_eq
#print axioms NCG.Deterministic.buildDistanceTable_size
#print axioms NCG.Budget.findPiece_spec
#print axioms NCG.Budget.pieceTable_spec
#print axioms NCG.Deterministic.product_bits
#print axioms NCG.Deterministic.total_bits
#print axioms NCG.Deterministic.orient_load
#print axioms NCG.Deterministic.run_updates

-- Running time of the graph-only program in Lemma 2.3.
#print axioms NCG.Time.matrix_certificate
#print axioms NCG.Time.time_degree
#print axioms NCG.Time.time_exact
#print axioms NCG.Time.time_bound
#print axioms NCG.Time.buyer_certificate
#print axioms NCG.Time.input_bit_bound
#print axioms NCG.Time.execute_agrees
#print axioms NCG.Time.polynomial_buyers
#print axioms NCG.Time.withLength_agrees
#print axioms NCG.Time.buyer_agrees
#print axioms NCG.Time.Term.execute_eq
#print axioms NCG.Time.Term.execute_spec
#print axioms NCG.Time.Term.polynomial_eval
#print axioms NCG.Time.Term.bill_le_pow
#print axioms NCG.Time.Term.degree_le
#print axioms NCG.Time.Term.fits
#print axioms NCG.Time.Term.packed_correct
#print axioms NCG.Time.Term.executed_product
#print axioms NCG.Time.Term.executed_add
#print axioms NCG.Time.Term.executed_lookup
#print axioms NCG.Time.Term.executed_partial_sum
#print axioms NCG.Time.Gates.schoolbook_spec
#print axioms NCG.Time.Gates.ripple_spec
#print axioms NCG.Time.Gates.scanPacket_spec
#print axioms NCG.Time.fee_covers
#print axioms NCG.Time.scanFirst_eq
#print axioms NCG.Time.scanSum_eq
#print axioms NCG.Time.scanGet_eq
#print axioms NCG.Time.pieces_eval
#print axioms NCG.Time.find_eval
#print axioms NCG.Time.distance_eval
#print axioms NCG.Time.overlapSize_eval
#print axioms NCG.Time.loads_eval
#print axioms NCG.Time.orientBits_eval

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
        `NCG.uniformMargin_of_buyers, `NCG.UniformMargin.strictNE] do
      unless seen.contains c do throwError "{root} missing dependency {c}"
    for c in #[`NCG.Fold.cover, `NCG.Fold.move, `NCG.Fold.card_lower,
        `NCG.Fold.geometry_of_overlap, `NCG.overlap, `NCG.transfer,
        `NCG.buyerProfile, `NCG.balancedBuyerProfile, `NCG.finiteConstructionByAveraging,
        `DegreeDiameter.halvedFlagGraph_ediam_le] do
      if seen.contains c then throwError "{root} uses previous proof via {c}"
    logInfo m!"Proof path passed for {root} ({count} local dependencies)."


/- Check that the proof about the timed output uses the actual table,
   orientation and all-deviations theorem. Check the packed statement,
   arithmetic and lookup implementations on their own proof paths. -/
open Lean in
run_cmd do
  let env ← getEnv
  for (root, required) in #[
      (`NCG.Time.polynomial_buyers,
        #[`NCG.Time.execute_agrees, `NCG.Time.buyer_agrees, `NCG.Time.withLength_agrees,
          `NCG.Time.distance_eval, `NCG.Time.longest_eval, `NCG.Time.find_eval,
          `NCG.Time.pieces_eval, `NCG.Time.loads_eval, `NCG.Time.overlapSize_eval,
          `NCG.Time.orientBits_eval, `NCG.Time.decode_collect, `NCG.Deterministic.assign_spec,
          `NCG.uniformMargin_of_buyers, `NCG.repairTest_of_sum, `NCG.Time.time_bound,
          `NCG.Time.Term.bill_le_pow, `NCG.Time.buyer_certificate,
          `NCG.Time.Term.execute_eq, `NCG.Time.scanAny_eq, `NCG.Time.scanAll_eq,
          `NCG.Time.scanSum_eq, `NCG.Time.scanMax_eq, `NCG.Time.scanFirst_eq,
          `NCG.Time.scanGet_eq, `NCG.Time.fee_covers]),
      (`NCG.Time.matrix_certificate,
        #[`NCG.Time.Term.packed_correct, `NCG.Time.Term.fits, `NCG.Time.unpack_pack,
          `NCG.Time.time_exact, `NCG.Time.input_bit_bound, `NCG.Time.Term.polynomial_eval,
          `NCG.Time.Term.degree_le, `NCG.Time.Term.execute_eq]),
      (`NCG.Time.Term.executed_product,
        #[`NCG.Time.Gates.schoolbook_spec, `NCG.Time.Gates.ripple_spec,
          `NCG.Time.Term.fits, `NCG.Time.fee_covers]),
      (`NCG.Time.Term.executed_lookup,
        #[`NCG.Time.Gates.scanPacket_spec, `NCG.Time.Gates.wordEq_spec,
          `NCG.Time.scanGet_eq, `NCG.Time.Term.fits, `NCG.Time.fee_covers])] do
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
    for c in required do
      unless seen.contains c do throwError "{root} missing dependency {c}"
    logInfo m!"Proof path passed for {root} ({count} local dependencies)."
