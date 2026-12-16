"""Ensure the printed interfaces track the new proof, including constants.

Each test checks an unchanged proof term against a deliberately modified
target. The source files are read only. Rejections are interface checks,
not mathematical counterexamples to the modified propositions.
"""
from statement_tests import run, root

joint = (root / "NCG" / "Joint.lean").read_text(encoding="utf-8")
# Use the actual statement but close it by a direct reference to the
# compiled theorem, so every mutation tests the target alone.
joint = joint[joint.index("theorem joint"):].split(" := by\n  intro d P")[0]
joint = joint.replace("theorem joint", "example") + " :=\n  joint k q hk hprime hq\n"
header = """import NCG
open scoped Classical ENNReal symmDiff
namespace NCG.Statement
"""
geometry = """
open NCG.Fold
variable {K : Type} [Field K] [Finite K] {k : ℕ}

example (hk : 2 ≤ k) (u v : E K k) :
    steps R (2*k-1) u v ↔
      ∀ r : Fin (2*k+1+1), r.val % 2 = 1 → r.val < 2*k+1 →
        v.1 r.rev ⊓ (pol K k u).1 r ≠ ⊥ :=
  Incidence.steps_iff hk u v

example (hk : 2 ≤ k) (u v : E K k) (h : R u v) :
    Nat.card {X // Transfer.exclusive R (2*k-1) u v X} = Nat.card K ^ (k*(2*k-1)) :=
  card_exclusive hk u v h

example [Fintype (E K k)] (hk : 2 ≤ k) :
    let q := Nat.card K
    let G := eraseLoops (@R K _ k)
    let d := (q+1)^k
    let P := (d:ℝ)^(2*k-1)
    let η := 2*(k:ℝ)^2/q
    q^(2*k^2) ≤ Fintype.card (E K k) ∧ Fintype.card (E K k) ≤ d^(2*k) ∧
    (1-η) * (d:ℝ)^(2*k) ≤ (Fintype.card (E K k):ℝ) ∧
    (∀ u v, G u v → (1-2*η)*P ≤ ((priv G (2*k) u v).card : ℝ)) ∧
    (∀ v z, v ≠ z → ((ball G (2*k) v ∩ ball G (2*k) z).card : ℝ) ≤
      (η + 2/d)*P) :=
  Paper.sharpFlags hk
"""
end = "\nend NCG.Statement\n"
cases = [
    (joint, "deviation coefficient", "α / 20", "α / 19"),
    (joint, "symmetric difference", "A ∆ S u", "A ∪ S u"),
    (joint, "one buyer per edge", "v ∈ S u → u ∉ S v", "v ∈ S u → u ∈ S v"),
    (joint, "half-degree balance", "2*(S u).card+1", "2*(S u).card+2"),
    (geometry, "complementary rank", "v.1 r.rev", "v.1 r"),
    (geometry, "walk length", "steps R (2*k-1)", "steps R (2*k)"),
    (geometry, "exact exponent", "Nat.card K ^ (k*(2*k-1))", "Nat.card K ^ (k*(2*k))"),
    (geometry, "private targets", "(1-2*η)*P", "(1-3*η)*P"),
    (geometry, "ball intersections", "(η + 2/d)*P", "(η + 4/d)*P"),
]
for source in (joint, geometry):
    result = run(header + source + end)
    if result.returncode:
        raise RuntimeError(result.stdout)
print("Joint and geometric interfaces compiled.")
for source, name, old, new in cases:
    if source.count(old) != 1:
        raise RuntimeError("The test input changed for " + name)
    result = run(header + source.replace(old, new) + end)
    if not result.returncode or "type mismatch" not in result.stdout.lower():
        raise RuntimeError("Unexpected response for " + name + "\n" + result.stdout)
    print("Rejected changed statement with type mismatch -- " + name)
print(f"All {len(cases)} revised-interface tests passed.")
