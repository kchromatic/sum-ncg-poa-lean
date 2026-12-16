import NCG.BuyerAlgorithm
import NCG.Time.Language

namespace NCG.Time
abbrev Load := Ty.prod NM NM
abbrev Loads := Ty.vec .e Load
def bitAt {n : ℕ} (a : Matrix n Bool) (u v : Fin n) (b : Bool) : Bool := if b then a u v else a v u
def loadAt {n : ℕ} (p : Matrix n ℕ × Matrix n ℕ) (u v : Fin n) (b : Bool) : ℕ := if b then p.1 u v else p.2 u v
structure Represents {n m : ℕ} (a : Fin (n*n) → Matrix n Bool) (E : Fin m → Fin n → Bool → Finset (Fin n)) : Prop where
  bound : m ≤ n*n
  live : ∀ (i : Fin m) (u v : Fin n) (b : Bool), bitAt (a (Fin.castLE bound i)) u v b = true ↔ v ∈ E i u b
  pad : ∀ (i : Fin (n*n)), m ≤ i.val → ∀ u v, a i u v = false

end NCG.Time
