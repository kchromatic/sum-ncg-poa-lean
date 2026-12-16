import NCG.Lifting
import NCG.Steering
import NCG.Overlap

/-!
# Backward traces, exact reachability and overlap

Starting from a failed final condition, either rule traces the error back
to an interior rank with an error one larger at each step. For routing
we construct walks taking the preferred choices simultaneously for every
target rank. For overlap we count reachable endpoints that have no trace
avoiding the preferred choices for one fixed target space.

The two arguments use the actual partial flags of the compatibility graph
and the two rows of the backward trace lemma, respectively.
-/

open Module DegreeDiameter NCG.FlagCount NCG.Steering

namespace NCG.Incidence

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ℕ}

theorem eq_if_le_one (R U : Submodule K V)
    (h : finrank K U = finrank K R) (hd : delta R U ≤ 1) : U = R := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U R
  have hl := Submodule.finrank_mono (inf_le_left : U ⊓ R ≤ U)
  unfold delta at hd
  have he : U ⊓ R = U := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  exact he.symm.trans (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega))

section Backwards

variable {h p T : ℕ}

/-- A failure strictly above the boundary values can be traced all the way
back. Each step raises f by one and changes the rank by one. -/
private theorem follow_back (f : ℕ → ℕ → ℕ) (b : ℕ) (hb : b ≤ h)
    (hzero : ∀ t ≤ T, f t 0 = b) (hlast : ∀ t ≤ T, f t h = h-b)
    (hstep : ∀ t, t < T → ∀ j, interiorRank h p (t+1) j →
      f (t+1) j + 1 = max (f t (j-1)) (f t (j+1))) :
    ∀ t ≤ T, ∀ j, interiorRank h p t j → Nat.dist j b < f t j →
      ∃ i, interiorRank h p 0 i ∧ Nat.dist i j ≤ t ∧ f 0 i = t + f t j := by
  intro t
  induction t with
  | zero =>
    intro _ j hj _
    exact ⟨j, hj, by simp, by simp⟩
  | succ t ih =>
    intro ht j hj hgap
    have hm := hstep t ht j hj
    have hjp := hj.1
    have hp : ∃ a, retained h p t a ∧ Nat.dist a j = 1 ∧ f t a = f (t+1) j + 1 := by
      by_cases hh : f t (j+1) ≤ f t (j-1)
      · rw [max_eq_left hh] at hm
        exact ⟨j-1, (neighbors hj).1, by unfold Nat.dist; omega, hm.symm⟩
      · rw [max_eq_right (le_of_not_ge hh)] at hm
        exact ⟨j+1, (neighbors hj).2, by unfold Nat.dist; omega, hm.symm⟩
    obtain ⟨a, ha, had, haf⟩ := hp
    have hgap' : Nat.dist a b < f t a := by
      unfold Nat.dist at had hgap ⊢
      omega
    have hai : interiorRank h p t a := by
      rcases ha with rfl | rfl | ha
      · rw [hzero t (by omega)] at hgap'
        unfold Nat.dist at hgap'
        omega
      · rw [hlast t (by omega)] at hgap'
        unfold Nat.dist at hgap'
        omega
      · exact ha
    obtain ⟨i, hi, hid, hif⟩ := ih (by omega) a hai hgap'
    refine ⟨i, hi, ?_, by omega⟩
    unfold Nat.dist at had hid ⊢
    omega

/-- Lemma 4.2, first row. Missing R at its rank forces an initial error
of at least T+2 at an interior rank within T of the target rank. -/
theorem trace_back_toward (F : Trace K V h p T) (R : Submodule K V)
    (htake : F.follows (takes R)) (hi : interiorRank h p T (finrank K R))
    (hmiss : F.space T (finrank K R) ≠ R) :
    ∃ i, interiorRank h p 0 i ∧ Nat.dist i (finrank K R) ≤ T ∧
      delta R (F.space 0 i) = T + delta R (F.space T (finrank K R)) ∧
      T+2 ≤ delta R (F.space 0 i) := by
  have hf : 2 ≤ delta R (F.space T (finrank K R)) := by
    by_contra hn
    exact hmiss (eq_if_le_one R _ (F.rank T le_rfl _ (.inr (.inr hi))) (by omega))
  obtain ⟨i, h₁, h₂, h₃⟩ := follow_back (p := p) (T := T) (h := h)
    (fun t j ↦ delta R (F.space t j)) (finrank K R) hi.2.1.le
    (fun t ht ↦ by
      rw [F.zero t ht, delta, bot_sup_eq, bot_inf_eq, finrank_bot, Nat.sub_zero])
    (fun t ht ↦ by
      rw [F.last t ht, delta, top_sup_eq, top_inf_eq, finrank_top, F.dim])
    (fun _ ht _ hj ↦ (F.update R ht hj).1 htake) T le_rfl _ hi (by simp; omega)
  exact ⟨i, h₁, h₂, h₃, by omega⟩

/-- Lemma 4.2, second row. Here the failure is that the final space
at complementary rank is not a complement of R. -/
theorem trace_back_away (F : Trace K V h p T) (R : Submodule K V)
    (havoid : F.follows (avoids R)) (hi : interiorRank h p T (h - finrank K R))
    (hmiss : ¬ IsCompl (F.space T (h - finrank K R)) R) :
    ∃ i, interiorRank h p 0 i ∧ Nat.dist i (h - finrank K R) ≤ T ∧
      h - delta R (F.space 0 i) = T + (h - delta R (F.space T (h - finrank K R))) ∧
      T+2 ≤ h - delta R (F.space 0 i) := by
  have hr := R.finrank_le.trans F.dim.le
  have hf : 2 ≤ h - delta R (F.space T (h - finrank K R)) := by
    let U := F.space T (h - finrank K R)
    have hu : finrank K U = h - finrank K R := F.rank T le_rfl _ (.inr (.inr hi))
    have hg := Submodule.finrank_sup_add_finrank_inf_eq U R
    have hs := Submodule.finrank_mono (show U ⊓ R ≤ U ⊔ R from inf_le_left.trans le_sup_left)
    change 2 ≤ h - delta R U
    by_contra hn
    unfold delta at hn
    have hz : finrank K ↑(U ⊓ R) = 0 := by omega
    have ht : U ⊔ R = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [F.dim]; omega)
    exact hmiss ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hz), codisjoint_iff.mpr ht⟩
  obtain ⟨i, h₁, h₂, h₃⟩ := follow_back (p := p) (T := T) (h := h)
    (fun t j ↦ h - delta R (F.space t j)) (h - finrank K R) (Nat.sub_le _ _)
    (fun t ht ↦ by
      rw [F.zero t ht, delta, bot_sup_eq, bot_inf_eq, finrank_bot, Nat.sub_zero])
    (fun t ht ↦ by
      rw [F.last t ht, delta, top_sup_eq, top_inf_eq, finrank_top, F.dim])
    (fun _ ht _ hj ↦ (F.update R ht hj).2 havoid) T le_rfl _ hi (by simp; omega)
  exact ⟨i, h₁, h₂, h₃, by omega⟩

end Backwards

noncomputable section

variable [Finite K] [Finite V]

private abbrev E (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  EvenPartialFlag (K := K) (V := V) (n := 2*k+1)
private abbrev O (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  OddPartialFlag (K := K) (V := V) (n := 2*k+1)
private abbrev H (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  FlagVertex K V (2*k+1)
private abbrev Rule (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Submodule K V → Submodule K V → Submodule K V → Prop

private def parity : H K V k → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Entries at omitted ranks are ignored. Choosing a completion makes
both boundary entries available on either side. -/
private def representative : H K V k → CompleteFlag K V (2*k+1)
  | .inl P => P.property.choose
  | .inr Q => Q.property.choose

private def row (P : H K V k) (j : ℕ) : Submodule K V :=
  representative P ⟨min j (2*k+1), by omega⟩

private theorem row_even (P : E K V k) (j : Fin (2*k+1+1)) (hj : j.val % 2 = 0) :
    row (.inl P) j.val = P.1 j := by
  have he : PartialFlag.ofComplete 0 (representative (.inl P)) = P :=
    Subtype.ext P.property.choose_spec
  unfold row
  rw [show (⟨min j.val (2*k+1), by omega⟩ : Fin (2*k+1+1)) = j by ext; simp; omega]
  exact ofComplete_space_eq_of_mod he j hj

private theorem row_odd (Q : O K V k) (j : Fin (2*k+1+1)) (hj : j.val % 2 = 1) :
    row (.inr Q) j.val = Q.1 j := by
  have he : PartialFlag.ofComplete 1 (representative (.inr Q)) = Q :=
    Subtype.ext Q.property.choose_spec
  unfold row
  rw [show (⟨min j.val (2*k+1), by omega⟩ : Fin (2*k+1+1)) = j by ext; simp; omega]
  exact ofComplete_space_eq_of_mod he j hj

private def obeys (rule : Rule K V) (P Q : H K V k) : Prop :=
  ∀ j, 0 < j → j < 2*k+1 → j%2 = parity Q →
    row P (j-1) ≤ row Q j ∧ row Q j ≤ row P (j+1) ∧
    rule (row P (j-1)) (row Q j) (row P (j+1))

/-- A trace with the indicated endpoints. This predicate needs only
the retained spaces and the local rule. In the counting argument each
extension comes from an actual compatibility edge. -/
private def traced (rule : Rule K V) (P : H K V k) (m : ℕ) (Q : H K V k) : Prop :=
  parity Q = (parity P + m)%2 ∧
  ∃ F : Trace K V (2*k+1) (parity P) m,
    F.follows rule ∧ F.space 0 = row P ∧ F.space m = row Q

omit [FiniteDimensional K V] [Finite K] [Finite V] in
private theorem row_zero (P : H K V k) : row P 0 = ⊥ := (representative P).space_zero
omit [FiniteDimensional K V] [Finite K] [Finite V] in
private theorem row_last (P : H K V k) : row P (2*k+1) = ⊤ := by
  unfold row
  simp only [min_self]
  exact (representative P).space_last

omit [FiniteDimensional K V] [Finite K] [Finite V] in
private theorem row_rank (P : H K V k) {j : ℕ} (hj : j ≤ 2*k+1) :
    finrank K (row P j) = j := by
  unfold row
  rw [(representative P).finrank_space]
  exact min_eq_left hj

omit [FiniteDimensional K V] [Finite K] [Finite V] in
private theorem traced_zero (rule : Rule K V) (P : H K V k) : traced rule P 0 P := by
  refine ⟨by cases P <;> simp [parity], ⟨?_, fun _ ↦ row P, fun _ _ ↦ row_zero P,
    fun _ _ ↦ row_last P, ?_, ?_⟩, ?_, rfl, rfl⟩
  · rw [← finrank_top K V, ← row_last P, row_rank _ le_rfl]
  · intro _ _ j hj
    apply row_rank
    unfold retained interiorRank at hj
    omega
  · intro _ ht
    omega
  · intro _ ht
    omega

omit [FiniteDimensional K V] [Finite K] [Finite V] in
private theorem traced_snoc {rule : Rule K V} {P Q W : H K V k} {m : ℕ}
    (h : traced rule P m Q) (hstep : flagStep Q W) (ho : obeys rule Q W) :
    traced rule P (m+1) W := by
  obtain ⟨hq,F,hF,hstart,hend⟩ := h
  have hw : parity W = (parity P + (m+1))%2 := by
    cases Q <;> cases W <;> simp [flagStep,parity] at hstep hq ⊢ <;> omega
  let S := fun t ↦ if t ≤ m then F.space t else row W
  have old (t : ℕ) (ht : t ≤ m) : S t = F.space t := if_pos ht
  have new : S (m+1) = row W := if_neg (by omega)
  have update (t : ℕ) (ht : t < m+1) (j : ℕ)
      (hj : interiorRank (2*k+1) (parity P) (t+1) j) :
      S t (j-1) ≤ S (t+1) j ∧ S (t+1) j ≤ S t (j+1) ∧
      rule (S t (j-1)) (S (t+1) j) (S t (j+1)) := by
    by_cases hlt : t < m
    · rw [old t hlt.le, old (t+1) hlt]
      exact ⟨(F.chain t hlt j hj).1, (F.chain t hlt j hj).2, hF t hlt j hj⟩
    · have htm : t = m := by omega
      subst t
      rw [new, old _ le_rfl, hend]
      exact ho j hj.1 hj.2.1 (hj.2.2.trans hw.symm)
  refine ⟨hw, ⟨F.dim, S, ?_, ?_, ?_, fun t ht j hj ↦
    ⟨(update t ht j hj).1, (update t ht j hj).2.1⟩⟩,
    fun t ht j hj ↦ (update t ht j hj).2.2, (old 0 (by omega)).trans hstart, new⟩
  · intro t ht
    by_cases ht' : t ≤ m
    · rw [old t ht', F.zero t ht']
    · rw [show t = m+1 by omega, new, row_zero]
  · intro t ht
    by_cases ht' : t ≤ m
    · rw [old t ht', F.last t ht']
    · rw [show t = m+1 by omega, new, row_last]
  · intro t ht j hj
    by_cases ht' : t ≤ m
    · rw [old t ht', F.rank t ht' j hj]
    · rw [show t = m+1 by omega, new]
      apply row_rank
      unfold retained interiorRank at hj
      omega

private theorem obey_even {rule : Rule K V} {P : E K V k}
    (x : {Q // Compatible P Q})
    (hx : ∀ i, rule (P.1 (evenLowerRank k i)) (evenCompletionCoordinates k P x i).space
      (P.1 (evenUpperRank k i))) : obeys rule (.inl P) (.inr x.1) := by
  intro j hj hj' hpar
  change j%2 = 1 at hpar
  let i : Fin k := ⟨j/2, by omega⟩
  have ht : j = (oddMiddleRank k i).val := by simp [i]; omega
  have ha : j-1 = (evenLowerRank k i).val := by simp [i]; omega
  have hb : j+1 = (evenUpperRank k i).val := by simp [i]; omega
  rw [ha,hb,ht,row_even _ _ (by simp),row_even _ _ (by simp),row_odd _ _ (by simp),
    ← ofComplete_space_eq_of_mod (completeOfEvenCompatibility_odd k P x) _ (by simp),
    ← evenCompletionCoordinates_space k P x]
  exact ⟨(evenCompletionCoordinates k P x i).lower, (evenCompletionCoordinates k P x i).upper, hx i⟩

private theorem obey_odd {rule : Rule K V} {Q : O K V k}
    (x : {P // Compatible P Q})
    (hx : ∀ i, rule (Q.1 (oddLowerRank k i)) (oddCompletionCoordinates k Q x i).space
      (Q.1 (oddUpperRank k i))) : obeys rule (.inr Q) (.inl x.1) := by
  intro j hj hj' hpar
  change j%2 = 0 at hpar
  let i : Fin k := ⟨j/2-1, by omega⟩
  have ht : j = (evenMiddleRank k i).val := by simp [i]; omega
  have ha : j-1 = (oddLowerRank k i).val := by simp [i]; omega
  have hb : j+1 = (oddUpperRank k i).val := by simp [i]; omega
  rw [ha,hb,ht,row_odd _ _ (by simp),row_odd _ _ (by simp),row_even _ _ (by simp),
    ← ofComplete_space_eq_of_mod (completeOfOddCompatibility_even k Q x) _ (by simp),
    ← oddCompletionCoordinates_space k Q x]
  exact ⟨(oddCompletionCoordinates k Q x i).lower, (oddCompletionCoordinates k Q x i).upper, hx i⟩

private def toward_all (X : E K V k) : Rule K V :=
  fun A M B ↦ ∀ j : Fin (2*k+1+1), j.val % 2 = 0 → takes (X.1 j) A M B

private theorem select_middle (X : E K V k) {A B : Submodule K V}
    (hab : A ≤ B) (hf : finrank K B = finrank K A + 2) :
    ∃ M : IntermediateSubspace A B, toward_all X A M.space B := by
  obtain ⟨F, hF⟩ := X.property
  have hX : PartialFlag.ofComplete 0 F = X := Subtype.ext hF
  obtain ⟨M, ht⟩ := joint_choice (fun i ↦ F i)
    (fun i j ↦ (le_total i j).imp (fun h ↦ F.strictMono_space.monotone h)
      (fun h ↦ F.strictMono_space.monotone h)) hab hf
  refine ⟨M, ?_⟩
  intro j hj
  rw [← ofComplete_space_eq_of_mod hX j hj]
  exact ht j

private theorem select_step (X : E K V k) (U : H K V k) :
    ∃ W, flagStep U W ∧ obeys (toward_all X) U W := by
  cases U with
  | inl P =>
    have h (i : Fin k) := select_middle X (evenBoundary_le k P i) (evenBoundary_finrank k P i)
    choose c hc using h
    let x := oddCompatibleOfEvenCoordinates k P c
    refine ⟨.inr x.1, x.2, obey_even x ?_⟩
    rw [show evenCompletionCoordinates k P x = c from evenCompletionCoordinates_rightInverse k P c]
    exact hc
  | inr Q =>
    have h (i : Fin k) := select_middle X (oddBoundary_le k Q i) (oddBoundary_finrank k Q i)
    choose c hc using h
    let x := evenCompatibleOfOddCoordinates k Q c
    refine ⟨.inl x.1, x.2, obey_odd x ?_⟩
    rw [show oddCompletionCoordinates k Q x = c from oddCompletionCoordinates_rightInverse k Q c]
    exact hc

private theorem select_walk (X : E K V k) (P : H K V k) (m : ℕ) :
    ∃ W, flagReach P m W ∧ traced (toward_all X) P m W := by
  induction m with
  | zero => exact ⟨P, rfl, traced_zero _ _⟩
  | succ m ih =>
    obtain ⟨U,hu,htr⟩ := ih
    obtain ⟨W,hw,ho⟩ := select_step X U
    exact ⟨W, ⟨U,hu,hw⟩, traced_snoc htr hw ho⟩

/-- A sufficient criterion at any length of the right parity. If all
initial errors are at most m+1, the first row of the backward lemma
excludes a missed positive even target rank. -/
private theorem route (X : E K V k) (P : H K V k) (m : ℕ)
    (hp : (parity P + m)%2 = 0)
    (hinit : ∀ i, interiorRank (2*k+1) (parity P) 0 i →
      ∀ j : Fin (2*k+1+1), j.val % 2 = 0 → 0 < j.val →
        delta (X.1 j) (row P i) ≤ m+1) :
    flagReach P m (.inl X) := by
  obtain ⟨W, hw, hpar, F, hF, hstart, hend⟩ := select_walk X P m
  rw [hp] at hpar
  cases W with
  | inr _ => contradiction
  | inl Z =>
    have he : Z = X := by
      apply PartialFlag.ext
      intro j
      by_cases hj : j.val % 2 = 0
      · have hb := partialFlag_finrank_space_of_mod X j hj
        by_cases hz : j.val = 0
        · exact (Submodule.finrank_eq_zero.mp
            ((partialFlag_finrank_space_of_mod Z j hj).trans hz)).trans
            (Submodule.finrank_eq_zero.mp (hb.trans hz)).symm
        have htake : F.follows (takes (X.1 j)) := fun t ht a ha ↦ hF t ht a ha j hj
        have hi : interiorRank (2*k+1) (parity P) m (finrank K (X.1 j)) := by
          unfold interiorRank
          omega
        by_contra hn
        have hm : F.space m (finrank K (X.1 j)) ≠ X.1 j := by
          rw [hb, hend, row_even _ _ hj]
          exact hn
        obtain ⟨i,hi,_,_,hd⟩ := trace_back_toward F (X.1 j) htake hi hm
        rw [hstart] at hd
        have := hinit i hi j hj (by omega)
        omega
      · rw [partialFlag_space_eq_bot_of_mod_ne Z j hj, partialFlag_space_eq_bot_of_mod_ne X j hj]
    exact he ▸ hw

/-- Lemma 4.3(a). Covering by joint preferred choices. -/
theorem covering (P X : EvenPartialFlag (K := K) (V := V) (n := 2*k+1)) :
    flagReach (.inl P) (2*k) (.inl X) := by
  apply route X _ _ (by simp [parity])
  intro i _ j _ _
  have h := (distance_range (X.1 j) (row (.inl P) i)).2.1
  rw [finrank_eq_of_partialFlag X] at h
  omega

private theorem from_tests (hk : 2 ≤ k) (Y : O K V k) (X : E K V k)
    (h : ∀ r : Fin (2*k+1+1), r.val % 2 = 1 → r.val < 2*k+1 → X.1 r.rev ⊓ Y.1 r ≠ ⊥) :
    flagReach (.inr Y) (2*k-1) (.inl X) := by
  apply route X _ _ (by change (1+(2*k-1))%2=0; omega)
  intro a ha j hj hp
  simp only [interiorRank,parity] at ha
  let i : Fin (2*k+1+1) := ⟨a, by omega⟩
  have hi : i.val%2 = 1 := ha.2.2
  rw [show row (.inr Y) a = Y.1 i from row_odd Y i hi]
  obtain ⟨_, hb, he⟩ := distance_range (X.1 j) (Y.1 i)
  rw [finrank_eq_of_partialFlag X] at hb he
  by_contra hn
  obtain ⟨hr, hz⟩ := he.mp (by omega)
  rw [partialFlag_finrank_space_of_mod X j hj, partialFlag_finrank_space_of_mod Y i hi] at hr
  have hrev : i.rev = j := by apply Fin.ext; rw [Fin.val_rev]; omega
  apply h i hi (by omega)
  rw [hrev, inf_comm, hz]

/- Cutting a walk at time a and reversing the suffix. -/
omit [FiniteDimensional K V] [Finite K] [Finite V] in
private theorem cut {P Q : H K V k} (a b : ℕ) (h : flagReach P (a+b) Q) :
    ∃ U, flagReach P a U ∧ flagReach Q b U := by
  induction b generalizing Q with
  | zero => exact ⟨Q,h,rfl⟩
  | succ b ih =>
    obtain ⟨W,hw,hs⟩ := h
    obtain ⟨U,hu,hwu⟩ := ih hw
    have hr : flagStep Q W := by
      cases W <;> cases Q <;> exact hs
    refine ⟨U, hu, ?_⟩
    clear hu hw ih
    induction b generalizing U with
    | zero =>
      rw [flagReach] at hwu
      subst U
      exact ⟨Q, rfl, hr⟩
    | succ b ih' =>
      obtain ⟨Z,hz,hs'⟩ := hwu
      exact ⟨Z, ih' Z hz, hs'⟩

private theorem adjacent {P Q : H K V k} (h : flagStep P Q) :
    obeys (fun _ _ _ ↦ True) P Q := by
  cases P <;> cases Q
  · exact False.elim h
  · exact obey_even ⟨_,h⟩ (fun _ ↦ trivial)
  · exact obey_odd ⟨_,h⟩ (fun _ ↦ trivial)
  · exact False.elim h

/-- Descending by one rank per step always gives a subspace of the
starting space, and the final rank is retained. -/
private theorem descend {P Q : H K V k} {m : ℕ} (h : flagReach P m Q)
    (j : ℕ) (hj : 0 < j) (hn : j+m ≤ 2*k+1) (hp : (j+m)%2 = parity P) :
    j%2 = parity Q ∧ row Q j ≤ row P (j+m) := by
  induction m generalizing Q j with
  | zero =>
    rw [flagReach] at h
    subst Q
    exact ⟨hp,le_rfl⟩
  | succ m ih =>
    obtain ⟨U, hu, he⟩ := h
    have hi : j+(m+1) = j+1+m := by omega
    rw [hi] at hp hn ⊢
    obtain ⟨hp', hl⟩ := ih hu (j+1) (by omega) hn hp
    have hq : j%2 = parity Q := by
      cases U <;> cases Q <;> simp [parity, flagStep] at he hp' ⊢ <;> omega
    exact ⟨hq, ((adjacent he j hj (by omega) hq).2.1).trans hl⟩

/-- The line at the turn of the walk is contained in both spaces. -/
theorem common_line (hk : 2 ≤ k)
    (Y : OddPartialFlag (K := K) (V := V) (n := 2*k+1))
    (X : EvenPartialFlag (K := K) (V := V) (n := 2*k+1))
    (h : flagReach (.inr Y) (2*k-1) (.inl X)) (r : Fin (2*k+1+1))
    (hr : r.val % 2 = 1) (hi : r.val < 2*k+1) :
    ∃ L : Submodule K V, finrank K L = 1 ∧ L ≤ Y.1 r ∧ L ≤ X.1 r.rev := by
  have hb : r.rev.val + r.val = 2*k+1 := by rw [Fin.val_rev]; omega
  have he : r.rev.val % 2 = 0 := by omega
  rw [show 2*k-1 = r.val-1+(r.rev.val-1) by omega] at h
  obtain ⟨U, hu, hv⟩ := cut _ _ h
  have hy := (descend hu 1 (by decide) (by omega) (by change _ = 1; omega)).2
  have hx := (descend hv 1 (by decide) (by omega) (by change _ = 0; omega)).2
  rw [show 1+(r.val-1) = r.val by omega, row_odd _ _ hr] at hy
  rw [show 1+(r.rev.val-1) = r.rev.val by omega, row_even _ _ he] at hx
  exact ⟨row U 1, row_rank _ (by omega), hy, hx⟩

/-- Lemma 4.3(b), the incidence criterion with r.rev the complementary rank. -/
theorem reach_iff (hk : 2 ≤ k)
    (Y : OddPartialFlag (K := K) (V := V) (n := 2*k+1))
    (X : EvenPartialFlag (K := K) (V := V) (n := 2*k+1)) :
    flagReach (.inr Y) (2*k-1) (.inl X) ↔
      ∀ r : Fin (2*k+1+1), r.val % 2 = 1 → r.val < 2*k+1 → X.1 r.rev ⊓ Y.1 r ≠ ⊥ := by
  constructor
  · intro h r hr hi heq
    obtain ⟨L, hL, hy, hx⟩ := common_line hk Y X h r hr hi
    have hd := Submodule.finrank_mono (le_inf hx hy)
    rw [heq, finrank_bot, hL] at hd
    omega
  · exact from_tests hk Y X

/-- The same criterion on the folded relation, retaining stationary steps. -/
theorem steps_iff (hk : 2 ≤ k) (u v : Fold.E K k) :
    steps Fold.R (2*k-1) u v ↔
      ∀ r : Fin (2*k+1+1), r.val % 2 = 1 → r.val < 2*k+1 →
        v.1 r.rev ⊓ (Fold.pol K k u).1 r ≠ ⊥ :=
  (Fold.odd_endpoints u v (m := 2*k-1) (by omega)).symm.trans (reach_iff hk _ _)

/-- A specified exceptional successor needs at least one of the k coordinates
to equal its prescribed value. This counts their union using the independent
coordinate parametrization. -/
private theorem count_preferred {D : Type} [Finite D] (R : Submodule K V)
    (A B : Fin k → Submodule K V) (hab : ∀ i, A i ≤ B i)
    (hf : ∀ i, finrank K (B i) = finrank K (A i) + 2)
    (e : D → ∀ i, IntermediateSubspace (A i) (B i)) (he : Function.Injective e)
    (p : D → Prop)
    (hp : ∀ x, (∀ i, avoids R (A i) (e x i).space (B i)) → ¬ p x) :
    Nat.card {x // p x} * (Nat.card K+1) ≤ k * (Nat.card K+1)^k := by
  refine tuples (fun i ↦ IntermediateSubspace (A i) (B i))
    (fun i ↦ natCard_intermediate_eq (hab i) (hf i)) e he p
    (fun i x ↦ x.space = A i ⊔ (B i ⊓ R)) ?_ ?_
  · intro x hx
    by_contra! h
    exact hp x (fun i _ ↦ h i) hx
  · intro _ _ _ hx hy
    exact IntermediateSubspace.ext (hx.trans hy.symm)

/-- If X admits an all-avoiding walk, then each successor not admitting
one must have taken a prescribed choice in at least one coordinate. -/
private theorem rare (R : Submodule K V) (S : H K V k) (t : ℕ) (X : H K V k)
    (h : ¬ ¬ traced (avoids R) S t X) :
    Nat.card {Y // flagStep X Y ∧ ¬ traced (avoids R) S (t+1) Y} * (Nat.card K+1) ≤
      k * (Nat.card K+1)^k := by
  have ht := not_not.mp h
  cases X with
  | inl P =>
    have hc := count_preferred R
      (fun i ↦ P.1 (evenLowerRank k i)) (fun i ↦ P.1 (evenUpperRank k i))
      (evenBoundary_le k P) (evenBoundary_finrank k P)
      (evenCompletionCoordinates k P) (evenCompletionCoordinates_injective k P)
      (fun x ↦ ¬ traced (avoids R) S (t+1) (.inr x.1))
      (fun x hx hn ↦ hn (traced_snoc ht x.2 (obey_even x hx)))
    refine le_trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective
      (fun x ↦ ⟨.inr x.1.1, x.1.2, x.2⟩) ?_)) hc
    rintro ⟨_ | Q, hq⟩
    · exact False.elim hq.1
    · exact ⟨⟨⟨Q,hq.1⟩,hq.2⟩,rfl⟩
  | inr Q =>
    have hc := count_preferred R
      (fun i ↦ Q.1 (oddLowerRank k i)) (fun i ↦ Q.1 (oddUpperRank k i))
      (oddBoundary_le k Q) (oddBoundary_finrank k Q)
      (oddCompletionCoordinates k Q) (oddCompletionCoordinates_injective k Q)
      (fun x ↦ ¬ traced (avoids R) S (t+1) (.inl x.1))
      (fun x hx hn ↦ hn (traced_snoc ht x.2 (obey_odd x hx)))
    refine le_trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective
      (fun x ↦ ⟨.inl x.1.1, x.1.2, x.2⟩) ?_)) hc
    rintro ⟨P | _, hp⟩
    · exact ⟨⟨⟨P,hp.1⟩,hp.2⟩,rfl⟩
    · exact False.elim hp.1

/-- A common endpoint rules out an avoiding trace from the second
source. A failure at complementary rank would trace back to R itself. -/
private theorem cannot_avoid (hk : 2 ≤ k) (Y Z : O K V k)
    (r : Fin (2*k+1+1)) (hr : r.val % 2 = 1) (hi : r.val < 2*k+1)
    (hne : Y.1 r ≠ Z.1 r) (X : E K V k)
    (h : flagReach (.inr Y) (2*k-1) (.inl X)) :
    ¬ traced (avoids (Y.1 r)) (.inr Z) (2*k-1) (.inl X) := by
  rintro ⟨_, F, hF, hstart, hend⟩
  have hrank := partialFlag_finrank_space_of_mod Y r hr
  have hb : (r.rev).val = 2*k+1 - finrank K (Y.1 r) := by rw [Fin.val_rev]; omega
  have hp : (r.rev).val % 2 = 0 := by omega
  have hi' : interiorRank (2*k+1) (parity (.inr Z)) (2*k-1)
      (2*k+1 - finrank K (Y.1 r)) := by
    simp only [interiorRank, parity]
    omega
  have hm : ¬ IsCompl (F.space (2*k-1) (2*k+1 - finrank K (Y.1 r))) (Y.1 r) := by
    rw [← hb, hend, row_even X _ hp]
    exact fun hc ↦ (reach_iff hk Y X).mp h r hr hi (disjoint_iff.mp hc.1)
  obtain ⟨a, ha, _, _, hd⟩ := trace_back_away F (Y.1 r) hF hi' hm
  simp only [interiorRank, parity] at ha
  let i : Fin (2*k+1+1) := ⟨a, by omega⟩
  have hip : i.val % 2 = 1 := ha.2.2
  rw [hstart, show row (.inr Z) a = Z.1 i from row_odd Z i hip] at hd
  have hd' := (distance_range (Y.1 r) (Z.1 i)).1
  have hir := partialFlag_finrank_space_of_mod Z i hip
  unfold Nat.dist at hd'
  have hie : i = r := Fin.ext (by omega)
  rw [hie] at hd
  exact hne (eq_if_le_one (Y.1 r) (Z.1 r)
    ((partialFlag_finrank_space_of_mod Z r hr).trans hrank.symm) (by omega)).symm

/-- Lemma 4.4. The union bound costs at most k/(q+1) per step.
We count endpoints that have no trace avoiding the preferred choice,
which is sufficient for the intersection bound. -/
theorem overlap (hk : 2 ≤ k)
    (Y Z : OddPartialFlag (K := K) (V := V) (n := 2*k+1)) (h : Y ≠ Z) :
    Nat.card {X : EvenPartialFlag (K := K) (V := V) (n := 2*k+1) //
      flagReach (.inr Y) (2*k-1) (.inl X) ∧ flagReach (.inr Z) (2*k-1) (.inl X)} *
      (Nat.card K+1) ≤ k*(2*k-1) * ((Nat.card K+1)^k)^(2*k-1) := by
  obtain ⟨r,hr,hi,hne⟩ := mismatch Y Z h
  have hc := (propagate k ((Nat.card K+1)^k) (Nat.card K+1) flagStep (.inr Z)
    (flagReach (.inr Z)) (fun t W ↦ ¬ traced (avoids (Y.1 r)) (.inr Z) t W) (2*k-1)
    (fun _ hx ↦ hx) (fun _ _ hx ↦ hx) degree
    (fun hn ↦ hn (traced_zero _ _)) (rare (Y.1 r) (.inr Z))).2
  refine le_trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun x ↦ ⟨.inl x.1, x.2.2, cannot_avoid hk Y Z r hr hi hne x.1 x.2.1⟩) ?_)) hc
  intro x y heq
  exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val heq))

end
end NCG.Incidence
