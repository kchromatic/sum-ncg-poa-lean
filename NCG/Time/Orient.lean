import NCG.Time.Interface

/-!
# Exact orientation by a fixed bounded-word program

A pair of vertices is used as an address. Positions that do not represent
an ordered nonedge start with numerator zero, so they contribute nothing
to the comparisons even if their loads are arbitrary. The live rows are
followed by padding up to n². An iteration writes only its own output bit.

At the start of row j each numerator is at most (11(n+1))^j. The two
extra factors in the overflow bound cover summation over all addresses.
The proof also bounds the denominator-scaled old total before comparison.
-/

namespace NCG.Time
open Finset Deterministic
namespace Orientation

variable {n : ℕ}

private def inflate (g : Matrix n Bool) (p : Pair (rel g) → ℕ) : Matrix n ℕ :=
  fun i j => if h : ¬ rel g i j ∧ i ≠ j then p ⟨(i,j),h⟩ else 0

private theorem sum_inflate (g : Matrix n Bool) (p : Pair (rel g) → ℕ) :
    ∑ i, ∑ j, inflate g p i j = ∑ c, p c := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_subtype_add_sum_subtype
    (fun x : Fin n × Fin n => ¬ rel g x.1 x.2 ∧ x.1 ≠ x.2)]
  have he : ∀ c : Pair (rel g), inflate g p c.val.1 c.val.2 = p c :=
    fun c => dif_pos c.property
  have hn : ∀ c : {x : Fin n × Fin n // ¬(¬ rel g x.1 x.2 ∧ x.1 ≠ x.2)},
      inflate g p c.val.1 c.val.2 = 0 := fun c => dif_neg c.property
  simp only [he, hn, sum_const_zero, add_zero]

private def base (n : ℕ) := 11*(n+1)

private theorem power_le_cap (n k : ℕ) (hk : k ≤ n*n+2) :
    base n ^ k ≤ cap n := by
  have hp : base n ≤ 2 ^ base n := Nat.lt_two_pow_self.le
  refine (Nat.pow_le_pow_left hp k).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    base n*k ≤ base n*(n*n+2) := Nat.mul_le_mul_left _ hk
    _ ≤ (n+3)^5 := by
      unfold base
      nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^4), Nat.zero_le (n^5)]

private theorem base_le_cap (n : ℕ) : base n ≤ cap n := by
  simpa only [pow_one] using power_le_cap n 1 (by omega)

private theorem mul_le {k : ℕ} (hk : k ≤ n*n) :
    n*(n*base n ^ k) ≤ cap n := by
  have h : n ≤ base n := by unfold base; omega
  calc
    _ ≤ base n * (base n * base n ^ k) :=
      Nat.mul_le_mul h (Nat.mul_le_mul h le_rfl)
    _ = base n ^ (k+2) := by rw [pow_succ', pow_succ' _ k]
    _ ≤ cap n := power_le_cap n (k+2) (by omega)

private theorem row_le {k : ℕ} (hk : k ≤ n*n) : n*base n^k ≤ cap n := by
  have h : n ≤ base n := by unfold base; omega
  have ht := Nat.mul_le_mul_right (base n^k) h
  rw [← pow_succ'] at ht
  exact ht.trans (power_le_cap n (k+1) (by omega))

private theorem sum_le {k : ℕ} {f : Matrix n ℕ}
    (hf : ∀ i j, f i j ≤ base n^k) (i : Fin n) :
    ∑ j, f i j ≤ n * base n^k := by
  simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => hf i j)

private theorem sum_sq {k : ℕ} {f : Matrix n ℕ}
    (hf : ∀ i j, f i j ≤ base n^k) :
    ∑ i, ∑ j, f i j ≤ n * (n * base n^k) := by
  simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => sum_le hf i)

private theorem inf_le {k : ℕ} {g : Matrix n Bool} {p : Pair (rel g) → ℕ}
    (hp : ∀ c, p c ≤ base n^k) : ∀ i j, inflate g p i j ≤ base n^k := by
  intro i j
  unfold inflate
  split
  · apply hp
  · exact Nat.zero_le _

private theorem new_le {k μ : ℕ} {g : Matrix n Bool} {p : Pair (rel g) → ℕ}
    (hp : ∀ c, p c ≤ base n^k) (hμ : μ ≤ n)
    {r : Pair (rel g) → Bool → ℕ} (hr : ∀ c b, r c b ≤ μ) (b : Bool) :
    ∀ c, update μ r p b c ≤ base n^(k+1) := by
  intro c
  rw [pow_succ]
  apply Nat.mul_le_mul (hp c)
  have := hr c b
  unfold base factor
  omega

private theorem old_le {k μ : ℕ} {g : Matrix n Bool} {p : Pair (rel g) → ℕ}
    (hp : ∀ c, p c ≤ base n^k) (hμ : μ ≤ n) (hk : k < n*n) :
    (∑ c, p c) * (10*μ) ≤ cap n := by
  rw [← sum_inflate]
  calc
    _ ≤ (n * (n * base n^k)) * base n :=
      Nat.mul_le_mul (sum_sq (inf_le hp)) (by unfold base; omega)
    _ = n * (n * base n^(k+1)) := by rw [pow_succ, mul_assoc, mul_assoc]
    _ ≤ cap n := mul_le hk



/-- The state consists of the numerator matrix and an output tape. -/
abbrev State := Ty.prod NM Bits
abbrev Input := Ty.prod BM (.prod .num Loads)
abbrev Request := Ty.prod .num (.prod Load NM)
abbrev Step := Ty.prod Input (.prod .num State)

private def initial : Term Input State :=
  let g : Term Input BM := .fst .arg
  .pair (.tab .v (.tab .v
    (.cond (.or (g.up.up.at2 Term.ix.up Term.ix) (.eq Term.ix.up Term.ix))
      (.num 0) (.num 1))))
    (.tab .e (.bool false))

private def total : Term NM .num :=
  let a : Term NM NM := .arg
  .sum .v (.sum .v (a.up.up.at2 Term.ix.up Term.ix))

/-- The same instructions perform either of the two trials. -/
private def trial (b : Bool) : Term Request NM :=
  let mu : Term Request .num := .fst .arg
  let row : Term Request Load := .fst (.snd .arg)
  let p : Term Request NM := .snd (.snd .arg)
  let fwd := if b then row.fst else row.snd
  let bwd := if b then row.snd else row.fst
  .tab .v (.tab .v
    (.mul (p.up.up.at2 Term.ix.up Term.ix)
      (.sub (.add (.mul (.num 10) mu.up.up) (fwd.up.up.at2 Term.ix.up Term.ix))
        (bwd.up.up.at2 Term.ix.up Term.ix))))

private def choose : Term Request .bit :=
  .le (total.comp (trial true))
    (.mul (total.comp (.snd (.snd .arg))) (.mul (.num 10) (.fst .arg)))

private theorem initial_eval (g : Matrix n Bool) (μ : ℕ) (a : Val n Loads) :
    (initial.eval n (g,μ,a)).1 = inflate g (fun _ => 1) := by
  funext i j
  simp only [initial, Term.eval, Term.at2, Term.ix, Term.up, Span.len, dif_pos i.isLt,
    dif_pos j.isLt, Fin.eta, inflate, rel]
  by_cases he : g i j = true
  · simp [he]
  by_cases hij : i = j
  · simp [hij]
  simp [he, hij, ne_eq, ← Fin.ext_iff]

private theorem total_eval {k : ℕ} (hk : k ≤ n*n) {g : Matrix n Bool}
    {p : Pair (rel g) → ℕ} (hp : ∀ c, p c ≤ base n^k) :
    total.eval n (inflate g p) = ∑ c, p c := by
  have line (i : Fin n) : clip n (∑ j, inflate g p i j) = ∑ j, inflate g p i j :=
    clip_eq ((sum_le (inf_le hp) i).trans (row_le hk))
  have square := clip_eq ((sum_sq (inf_le hp)).trans (mul_le hk))
  simp only [total, Term.eval, Term.at2, Term.ix, Term.up, Span.len, dif_pos (Fin.isLt _),
    Fin.eta, line, square]
  exact sum_inflate g p

private theorem trial_eval {k μ : ℕ} (hk : k < n*n) (hμ : μ ≤ n)
    {g : Matrix n Bool} {p : Pair (rel g) → ℕ} (hp : ∀ c, p c ≤ base n^k)
    {r : Pair (rel g) → Bool → ℕ} (hr : ∀ c b, r c b ≤ μ)
    {a : Matrix n ℕ × Matrix n ℕ}
    (ha : ∀ (c : Pair (rel g)) b, loadAt a c.val.1 c.val.2 b = r c b)
    (b : Bool) :
    (trial b).eval n (μ,a,inflate g p) = inflate g (update μ r p b) := by
  have h10 : clip n (10*μ) = 10*μ :=
    clip_eq ((show 10*μ ≤ base n by unfold base; omega).trans (base_le_cap n))
  funext i j
  have step :
      (trial b).eval n (μ,a,inflate g p) i j =
        clip n (inflate g p i j * (clip n (10*μ + loadAt a i j b) - loadAt a i j (!b))) := by
    cases b <;> simp only [trial, Term.eval, Term.at2, Term.ix, Term.up, Span.len,
      dif_pos i.isLt, dif_pos j.isLt, Fin.eta, min_self, h10] <;> rfl
  rw [step]
  by_cases hv : ¬ rel g i j ∧ i ≠ j
  · let c : Pair (rel g) := ⟨(i,j),hv⟩
    have hc (d) : loadAt a i j d = r c d := ha c d
    have hsum : 10*μ + r c b ≤ base n := by
      have := hr c b
      unfold base
      omega
    rw [hc b, hc (!b), clip_eq (hsum.trans (base_le_cap n))]
    unfold inflate
    rw [dif_pos hv, dif_pos hv]
    exact clip_eq ((new_le hp hμ hr b c).trans (power_le_cap n (k+1) (by omega)))
  · simp [inflate, hv, clip]

private theorem choose_eval {k μ : ℕ} (hk : k < n*n) (hμ : μ ≤ n)
    {g : Matrix n Bool} {p : Pair (rel g) → ℕ} (hp : ∀ c, p c ≤ base n^k)
    {r : Pair (rel g) → Bool → ℕ} (hr : ∀ c b, r c b ≤ μ)
    {a : Matrix n ℕ × Matrix n ℕ}
    (ha : ∀ (c : Pair (rel g)) b, loadAt a c.val.1 c.val.2 b = r c b) :
    choose.eval n (μ,a,inflate g p) = bit μ r p := by
  have h10 : clip n (10*μ) = 10*μ :=
    clip_eq ((show 10*μ ≤ base n by unfold base; omega).trans (base_le_cap n))
  simp only [choose, Term.eval, min_self, trial_eval hk hμ hp hr ha,
    total_eval hk (new_le hp hμ hr true), total_eval hk.le hp, h10, clip_eq (old_le hp hμ hk), bit]


private def request : Term Step Request :=
  let env : Term Step Input := .fst .arg
  let idx : Term Step .num := .fst (.snd .arg)
  let st : Term Step State := .snd (.snd .arg)
  .pair env.snd.fst (.pair (env.snd.snd.get idx) st.fst)

/-- Record a chosen bit only at the address of the current iteration. -/
private def step : Term Step State :=
  let idx : Term Step .num := .fst (.snd .arg)
  let st : Term Step State := .snd (.snd .arg)
  let yes := choose.comp request
  .pair (.cond yes ((trial true).comp request) ((trial false).comp request))
    (.tab .e (.cond (.eq Term.ix idx.up) yes.up (st.snd.up.get Term.ix)))

private def state (x : Val n Input) (k : ℕ) : Val n State :=
  iter (fun i a => step.eval n (x,i,a)) (initial.eval n x) k

private theorem next (x : Val n Input) (k : ℕ) :
    state (n := n) x (k+1) = step.eval n (x,k,state (n := n) x k) := by
  rw [state, iter, ← state]

private theorem at_index (x : Val n Input) (k : ℕ) (i : Fin (n*n)) :
    (state (n := n) x (k+1)).2 i =
      if i.val = k then choose.eval n (request.eval n (x,k,state (n := n) x k))
      else (state (n := n) x k).2 i := by
  rw [next]
  simp only [step, Term.eval, Term.ix, Term.up, Span.len, dif_pos i.isLt,
    Fin.eta, decide_eq_true_eq]

private theorem stored (x : Val n Input) (i : Fin (n*n)) (t : ℕ) (hi : i.val < t) :
    (state (n := n) x t).2 i =
      choose.eval n (request.eval n (x,i.val,state (n := n) x i.val)) := by
  induction t with
  | zero => omega
  | succ k ih =>
    rw [at_index]
    split
    next he => rw [he]
    next hne => exact ih (by omega)

private theorem next_matrix (x : Val n Input) (k : ℕ) :
    (state (n := n) x (k+1)).1 =
      let q := request.eval n (x,k,state (n := n) x k)
      (trial (choose.eval n q)).eval n q := by
  rw [next]
  simp only [step, Term.eval]
  cases choose.eval n (request.eval n (x,k,state (n := n) x k)) <;> rfl

private theorem request_at {k : ℕ} (hk : k < n*n) (g : Matrix n Bool)
    (μ : ℕ) (a : Fin (n*n) → Matrix n ℕ × Matrix n ℕ) :
    request.eval n ((g,μ,a),k,state (n := n) (g,μ,a) k) =
      (μ,a ⟨k,hk⟩,(state (n := n) (g,μ,a) k).1) := by
  simp only [request, Term.eval, Span.len, dif_pos hk]


/-- Start at offset k in the fixed tape. The m live rows from that offset
suffice to determine the corresponding m bits, independently of all later
iterations. In particular no restriction is imposed on the padded rows. -/
private theorem suffix {m k : ℕ} (g : Matrix n Bool)
    (μ : ℕ) (a : Fin (n*n) → Matrix n ℕ × Matrix n ℕ) (hμ : μ ≤ n)
    (hkm : k + m ≤ n*n)
    (w : Fin m → Pair (rel g) → Bool → ℕ)
    (hw : ∀ i c b, w i c b ≤ μ)
    (ha : ∀ (i : Fin m) (c : Pair (rel g)) (b : Bool),
      loadAt (a ⟨k+i.val,by omega⟩) c.val.1 c.val.2 b = w i c b)
    (p : Pair (rel g) → ℕ)
    (hp : ∀ c, p c ≤ base n^k)
    (he : (state (n := n) (g,μ,a) k).1 = inflate g p)
    (i : Fin m) :
    (state (n := n) (g,μ,a) (n*n)).2 ⟨k+i.val,by simp only [Span.len]; omega⟩ =
      greedy μ m w p i := by
  induction m generalizing k p with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have hk : k < n*n := by omega
    have hfirst (c : Pair (rel g)) (b : Bool) :
        loadAt (a ⟨k,hk⟩) c.val.1 c.val.2 b = w 0 c b := ha 0 c b
    have hchoice := choose_eval hk hμ hp (hw 0) hfirst
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [greedy, Fin.cons_zero, stored _ _ _ (by simp; omega)]
      simp only [Fin.val_zero, add_zero, request_at hk, he, hchoice]
    · rw [greedy, Fin.cons_succ]
      have hnext : (state (n := n) (g,μ,a) (k+1)).1 =
          inflate g (update μ (w 0) p (bit μ (w 0) p)) := by
        rw [next_matrix, request_at hk, he]
        simp only [hchoice, trial_eval hk hμ hp (hw 0) hfirst]
      have htail (i' : Fin m) (c : Pair (rel g)) (b : Bool) :
          loadAt (a ⟨k+1+i'.val,by omega⟩) c.val.1 c.val.2 b = w i'.succ c b := by
        rw [← ha i'.succ c b]
        congr 3
        simp
        omega
      have h := ih (k := k+1) (by omega) (fun i' => w i'.succ)
        (fun i' => hw i'.succ) htail _ (new_le hp hμ (hw 0) _) hnext j
      refine Eq.trans ?_ h
      exact congrArg (fun z : Fin (n*n) => (state (n := n) (g,μ,a) (n*n)).2 z)
        (Fin.ext (by simp; omega))

end Orientation

open Orientation

/-- Uniform program for choosing the orientations. The weight table uses
one matrix for each of the two directions of each piece. -/
def orientBits : Term (.prod BM (.prod .num Loads)) Bits :=
  .snd (.loop .e initial step)

/-- The bounded-word program chooses every live orientation exactly as
the integer algorithm. The statement includes the tie-breaking convention. -/
theorem orientBits_eval {n m : ℕ} (g : Matrix n Bool) (μ : ℕ)
    (a : Fin (n*n) → Matrix n ℕ × Matrix n ℕ)
    (w : Fin m → Deterministic.Pair (rel g) → Bool → ℕ) (hm : m ≤ n*n) (hμ : μ ≤ n)
    (hw : ∀ i c b, w i c b ≤ μ)
    (ha : ∀ (i : Fin m) (c : Deterministic.Pair (rel g)) (b : Bool),
      loadAt (a (Fin.castLE hm i)) c.val.1 c.val.2 b = w i c b)
    (i : Fin m) : orientBits.eval n (g,μ,a) (Fin.castLE hm i) = Deterministic.orient μ w i := by
  have hold := suffix (k := 0) g μ a hμ (by omega : 0 + m ≤ n*n) w hw
    (by simpa only [zero_add, Fin.castLE] using ha)
    (fun _ => 1) (by intro; simp) (initial_eval g μ a) i
  simpa only [orientBits, Term.eval, Span.len, Fin.castLE, zero_add, state, orient] using hold

end NCG.Time
