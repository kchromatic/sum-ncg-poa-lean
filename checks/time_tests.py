"""Adversarial statement checks for the buyer time certificate.

Only the in-memory target changes. A type mismatch means that the
unchanged proof term does not prove that target by direct application.
"""
from statement_tests import run

src = """import NCG
namespace NCG.Time
variable {n : ℕ}

example (g : Matrix n Bool) (hn : 1 ≤ n) :
    bits n BM = n*n ∧ (buyer.execute n g).2 ≤ 7678306039040 * (bits n BM)^11 :=
  input_bit_bound g hn

example (g : Matrix n Bool) :
    (buyer.execute n g).2 = timePolynomial.eval n :=
  time_exact g

example (g : Matrix n Bool) (hc : conn (rel g))
    (hi : ∀ u, ¬ rel g u u) (hs : ∀ u v, rel g u v → rel g v u)
    (L : ℕ) (hL : 0 < L) (hd : ∀ u v, dist (rel g) u v ≤ L)
    (hatt : ∃ u v, dist (rel g) u v = L) :
    decode (buyer.execute n g).1 = (Deterministic.assign (rel g) L).1 :=
  execute_agrees g hc hi hs L hL hd hatt

example {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    Gates.schoolbook w w x y = (x*y, 11*w^2) :=
  Gates.schoolbook_spec hx hy

end NCG.Time
"""

cases = [
    ("matrix size", "bits n BM = n*n", "bits n BM = n"),
    ("coefficient", "7678306039040", "7678306039039"),
    ("exponent in bits", "(bits n BM)^11", "(bits n BM)^10"),
    ("exact charge", "timePolynomial.eval n", "timePolynomial.eval n + 1"),
    ("buyer direction", "decode (buyer.execute n g).1",
     "decode (fun i j => (buyer.execute n g).1 j i)"),
    ("gate count", "11*w^2", "10*w^2"),
]
result = run(src)
if result.returncode:
    raise RuntimeError(result.stdout)
print("Original matrix, running time, purchase equality and multiplier interfaces compiled.")
for label, old, new in cases:
    if src.count(old) != 1:
        raise RuntimeError("The test input changed for " + label)
    result = run(src.replace(old, new))
    if not result.returncode or "type mismatch" not in result.stdout.lower():
        raise RuntimeError("Unexpected response for " + label + "\n" + result.stdout)
    print("Rejected changed statement with type mismatch -- " + label)
print(f"All {len(cases)} time interface tests passed.")
