# The Price of Anarchy of the Sum Network Creation Game is Not Constant

**Paper authors**  
Morteza Alimi, Davide Bilò, Hans Gawendowicz and Pascal Lenzner

**Lean 4.32.2 · Formalization 2.0**

This repository contains the Lean formalization of the main results of the paper.
For infinitely many $n$, we construct a strict Nash equilibrium of the SUM
network creation game on $n$ players. Its social cost is
$\Omega(\sqrt{\log n / \log\log n})$ times the optimum. The same profile remains a strict
equilibrium throughout an interval of edge prices. The constructed graphs are
also strict sum swap equilibria of unbounded diameter.

[Read the game and main theorem](NCG/Statement.lean#L19-L70) ·
[See the proof map](docs/SUM_Lean_Verification_v2.pdf) ·
[Check the proof](#reproduce-the-checks)

The network is an undirected simple graph. A player can replace their entire
purchase set. The cost of reaching a different component is infinite.
The [unboundedness statement](NCG/Statement.lean#L67-L69) quantifies over
every proposed constant, with no graph existence assumption.

## Read the claims first

Open [NCG/Statement.lean](NCG/Statement.lean). This is an expanded mathematical
statement using Mathlib simple graphs, extended graph distance and extended
nonnegative real costs. Its proofs refer directly to the finished theorems.
No additional existence or concentration assumption appears in the main results.
The same strategy profile must withstand every unilateral replacement
throughout the price interval. The optimum is allowed to depend on the price.

| Claim | Lean name |
|---|---|
| Theorems 1.1 and 1.4 together | `NCG.Statement.finite` |
| The price interval is nonempty and starts at or above 2 | `NCG.Statement.nonvacuous` |
| On the relevant prices the supremum is a finite maximum over the usual n labels | `NCG.Statement.maximum` |
| Concrete construction over any presentation of the field | `NCG.Paper.flags` |
| Corollary 1.2 with uniform limits | `NCG.Paper.sequence` |
| No absolute upper bound on the SUM price of anarchy | `NCG.Statement.unbounded` |
| Corollary 1.3, literal limsup and strict witnesses | `NCG.Statement.fixedPrice`, `NCG.Paper.fixedPriceStrict` |
| Joint growth of welfare ratio and strict swap diameter | `NCG.Paper.growth` |
| Sufficient conditions on a general graph, Proposition 2.2 | `NCG.sufficient` |
| Corollary 5.2 for any fixed real penalty M ≥ n² | `NCG.Paper.positiveBudgets` |
| The very same folded graph over any presentation of the field | `NCG.Paper.positiveBudgetFlags` |
| Balanced budgets at M = n² and the ownership counterexample | `NCG.Paper.extensions` |

For the correspondence with the paper, see [the verification guide](docs/SUM_Lean_Verification_v2.pdf).
The budget game has a different social objective. The four results in
Section 1.3 of the paper are independent of this extension. The formalized
payer theorem establishes existence. The additional conditional-expectation
algorithm in Section 2.1 of the manuscript is outside the formalization.

## Positive budgets

In [NCG/PositiveBudgets.lean](NCG/PositiveBudgets.lean), read
`Paper.BudgetWitness` and `Budget.Penalty.Result`. They specify one profile with
the price guarantees and one exact budget vector valid for all penalties M ≥ n².
The feasible optimum T has diameter 2. The largest-diameter weak equilibrium W is
chosen from the full finite set, and the proof gives the ratio bound for W and T.
The strict witness S has diameter 2k. It need not be W.

## Reproduce the checks

Install Lean via elan, Git and Bash. Start from a freshly extracted directory.
Use the pinned toolchain and dependency revisions. Run

```bash
bash verify.sh
```

The first invocation fetches Lean, Mathlib and the binary cache. Allow several
gigabytes. The script runs the build, checks all axiom dependencies in the
local modules, and runs Lean's kernel replay tool over both local module trees.
To also replay the full imported environment of NCG into an empty environment,
use `bash verify.sh --fresh`. This extra step may take much longer and use more
memory. Both replay modes use the Lean kernel. The release check of version 2 ran the
standard kernel replay for all 54 project modules. Version 1 separately passed
the full transitive replay. The 53 earlier library source files are preserved
except for an extra import in the root file `NCG.lean`.

For a minimal check of the four principal results after obtaining the dependencies,
run `lake build NCG.Statement`. The expanded source in `NCG/Statement.lean`
is intended for reading in this project, with its imports.

[Audit.lean](Audit.lean) is a diagnostic program separate from the proofs. It
prints the axiom lists of important results and checks every local declaration,
including private and generated declarations. It fails on any axiom outside
`propext`, `Classical.choice`, and `Quot.sound`, on a local axiom or on an
unsafe declaration. It is not imported by any proof module.

No precompiled project files are included. The [clean base build](checks/base-build.txt)
was followed by [the new module, audit and kernel replay](checks/verification.txt)
on the pinned sources. The build used local Lake package overrides
to point to already downloaded archives of the precise commits in the manifest,
including Mathlib's ordinary dependency cache. That path is selected by the
optional environment variable `NCG_LOCAL_PACKAGES`. Leave it unset for normal
use. The 19 upstream linter warnings in DegreeDiameter/CompletionCount.lean
concern unused section variables and suggestions to use simp instead of simpa.
The NCG modules have no warnings.

### Optional tests of the theorem statements

All [ten tests](checks/statement-tests.txt) passed. After building the project, run `python3 checks/statement_tests.py`. This compiles
the expanded statement and then changes one mathematical detail at a time in
memory, asking Lean to check the original proof against each modified statement.
The checks target the game rules, finite parameters, strictness, and fixed-price
formula. Two tests limit unfolding of the limit superior and real operations
during elaboration to obtain a type mismatch instead of a timeout. The original
theorem is also checked with those settings. A rejection shows that the old proof
term no longer fits the modified statement. Some changes deliberately weaken a
claim and can be true in their own right. These checks complement the kernel
replay and a human reading of the definitions.

For the four [additional tests](checks/budget-tests.txt), run
`python3 checks/budget_tests.py`. These change the threshold on the disconnected
penalty, the budget alternatives, the optimum diameter and the PoA ratio.

## Attribution and scope

The ten source files under [DegreeDiameter/](DegreeDiameter/) are byte-for-byte
copies from [Cames van Batenburg and Korsky's Lean project](https://github.com/woutercvb/wewantmoore/tree/d59bd80ea93fabb9faf769e790ab47692645e022),
which accompanies [Asymptotically attaining the Moore bound](https://arxiv.org/abs/2608.03965).
The upstream Apache 2.0 license is included. The root file DegreeDiameter.lean
groups the subset used here. No prime interval results are needed.

The NCG development uses CK's precise flag types and counting and routing results.
It implements the new overlap bound, polarity, transfer of distances, payer
selection, strict equilibrium, welfare and asymptotic arguments. It also proves
separate steering inequalities matching the paper's presentation. See the guide
for differences between the formal and informal proof paths.

The theorem numbers refer to the development manuscript with its positive-budget
section enabled. The positive-budget proof is independent of the four main claims.
The Lean sources were generated with AI assistance. Kernel checking establishes
the formal propositions. The [guide](docs/SUM_Lean_Verification_v2.pdf)
explains how to compare them with the paper and where the proofs differ.
For instance, coverage uses the verified routing theorem and the payer argument
uses a finite exponential average. See [Third-party code](THIRD_PARTY.md) for
the copied sources and their license.

On systems with sha256sum, run `sha256sum -c SHA256SUMS` to check the archive
proof sources, build configuration, scripts and verification logs against the manifest.
The manifest excludes documentation and repository settings.
