"""Optional interface regression tests. Run after building the project.

Read the statement source into memory. Check the original file, then ensure
a change to each indicated part of the mathematical statement causes Lean
to reject the old proof. The project on disk is never modified.
"""
import os
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
src = (root / "NCG" / "Statement.lean").read_text(encoding="utf-8")
lake = ["lake"]
if os.environ.get("NCG_LOCAL_PACKAGES"):
    lake += ["--packages=" + os.environ["NCG_LOCAL_PACKAGES"]]


def run(source):
    return subprocess.run(lake + ["env", "lean", "--stdin"], input=source,
                          encoding="utf-8", cwd=root,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def check_changes():
    base = run(src)
    if base.returncode:
        raise RuntimeError(base.stdout)
    print("Original expanded statement compiled.")
    # For the two negative limsup tests, prevent unfolding real powers,
    # limsup, and the conversion to extended reals during elaboration.
    # Otherwise an intentionally wrong exponent can time out instead of
    # reporting the mismatch. Check the original under this setting too.
    limsrc = src.replace("theorem fixedPrice",
                         "attribute [local irreducible] Filter.limsup Real.rpow ENNReal.ofReal\n"
                         "theorem fixedPrice")
    base2 = run(limsrc)
    if base2.returncode:
        raise RuntimeError(base2.stdout)
    print("Original statement also compiled with local transparency settings for the limsup tests.")
    cases = [
        ("price interval", "α ≤ 5/6*(P:ℝ)", "α ≤ 6/5*(P:ℝ)"),
        ("ratio constant", "1-3/(d:ℝ)", "1+3/(d:ℝ)"),
        ("diameter", "ediam = ↑(2*k : ℕ)", "ediam = ↑(2*k+1 : ℕ)"),
        ("unilateral replacements", "u ∉ A → A ≠ S u →", "u ∉ A →"),
        ("Nash strictness", "cost S α u < cost", "cost S α u ≤ cost"),
        ("either endpoint pays", "v ∈ S u ∨ u ∈ S v", "v ∈ S u ∧ u ∈ S v"),
        ("vertex count", "q^(2*k^2) ≤ n", "q^(2*k^2+1) ≤ n"),
        ("swap strictness", "sumDist (network S) u < sumDist H u", "sumDist (network S) u ≤ sumDist H u"),
        ("fixed exponent", "((n:ℝ)^(1-ε))", "((n:ℝ)^(1+ε))"),
        ("ceiling correction", "((⌈1/ε⌉₊:ℝ)-1)", "((⌈1/ε⌉₊:ℝ)+1)"),
    ]
    for label, old, new in cases:
        if src.count(old) != 1:
            raise RuntimeError("The test input changed for " + label)
        source = limsrc if label in ("fixed exponent", "ceiling correction") else src
        result = run(source.replace(old, new))
        if not result.returncode or "type mismatch" not in result.stdout.lower():
            raise RuntimeError("Unexpected response for " + label + "\n" + result.stdout)
        print("Rejected changed statement with type mismatch -- " + label)
    print("All interface regression tests passed.")


if __name__ == "__main__":
    check_changes()

