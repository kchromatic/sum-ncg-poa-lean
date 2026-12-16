"""Optional regression tests for the positive-budget theorem.
The mutations never alter the files on disk.
"""
from statement_tests import run, root

# Join the penalty definition to the proofs using it, so each mutation
# has to typecheck against the actual proof, including the universal M.
src = (root / "NCG" / "BudgetPenalty.lean").read_text(encoding="utf-8")
strengthened = (root / "NCG" / "MarginFlags.lean").read_text(encoding="utf-8")
src = "import NCG.Margin\n" + src + "\n" + strengthened[strengthened.index("namespace NCG.Paper"):]
tests = [
    ("penalty floor", "∀ M : ℝ, (Fintype.card V : ℝ)^2 ≤ M", "∀ M : ℝ, (Fintype.card V : ℝ)^2 ≥ M"),
    ("budget rounding", "b u = (d+1)/2", "b u = (d+3)/2"),
    ("optimal diameter", "feasible b T ∧ diameter M T = 2", "feasible b T ∧ diameter M T = 1"),
    ("extremal ratio", "(k : ℝ) ≤ diameter M W / diameter M T", "(k : ℝ)+1 ≤ diameter M W / diameter M T"),
]
base = run(src)
if base.returncode:
    raise RuntimeError(base.stdout)
print("Original positive-budget theorem compiled.")
for label, old, new in tests:
    if src.count(old) != 1:
        raise RuntimeError("The test input changed for " + label)
    r = run(src.replace(old, new))
    if not r.returncode or "error:" not in r.stdout.lower() or any(
        t in r.stdout.lower() for t in ("timeout", "maximum recursion", "unexpected token", "unknown identifier")
    ):
        raise RuntimeError("Unexpected response for " + label + "\n" + r.stdout)
    print("Rejected modified statement -- " + label + " -- " +
          next(s for s in r.stdout.splitlines() if "error:" in s)[:175])
print("All four budget tests passed.")
