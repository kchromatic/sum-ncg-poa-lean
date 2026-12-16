# The Price of Anarchy of the Sum Network Creation Game Is Not Constant

**Paper authors**  
Morteza Alimi, Davide Bilò, Hans Gawendowicz and Pascal Lenzner

**Lean 4.32.2 · Formalization 3.0**

For infinitely many $n$, there is a strict Nash equilibrium of the sum network
creation game whose social cost is $\Omega(\sqrt{\log n/\log\log n})$ times the
optimum. One strategy profile works throughout a closed interval of prices.
Its graph is also a strict sum swap equilibrium. The same profile gives an
unbounded price of anarchy in the positive-budget game with diameter as
the social objective.

[Read the joint theorem](NCG/Joint.lean) ·
[Open the proof guide](docs/SUM_Lean_Verification_v3.pdf) ·
[Reproduce the checks](#reproduce-the-checks)

## What the proof says

Start with the definitions of [network, cost, social cost and price of
anarchy](NCG/Statement.lean). A player can replace their entire purchase set.
Either endpoint can buy an edge. Extended graph distance is infinite between
components. The comparison profile minimizes social cost over all valid profiles.

[NCG.Statement.joint](NCG/Joint.lean) states Theorems 1.1 and 1.4, the payer
balance, equation (9) and Corollary 5.2 together. The profile is quantified
before the price, the deviating player, the replacement set and the budget
penalty. For every legal replacement $A$ by player $u$, it gives

$$
c_u(S)+\frac{\alpha}{20}\lvert A\mathbin{\triangle}S_u\rvert
\le c_u(S_{-u},A).
$$

This additive formulation covers disconnected deviations as well as duplicate
purchases. The interval is $8P/d\le\alpha\le 5P/6$, where $d=(q+1)^k$ and
$P=d^{2k-1}$. Strictness follows as soon as the purchase set changes.

| Manuscript claim | Lean declaration |
|---|---|
| Priced and swap games, Theorems 1.1 and 1.4 | [NCG.Statement.finite](NCG/Statement.lean) |
| The interval is nonempty and starts at or above 2 | [NCG.Statement.nonvacuous](NCG/Statement.lean) |
| The supremum over all labellings is attained on the usual labels | [NCG.Statement.maximum](NCG/Statement.lean) |
| Uniform limits, Corollary 1.2 | [NCG.Paper.sequence](NCG/Paper.lean) |
| No absolute upper bound on the SUM price of anarchy | [NCG.Statement.unbounded](NCG/Statement.lean) |
| Limsup at the exact price and strict witnesses, Corollary 1.3 | [NCG.Statement.fixedPrice](NCG/Statement.lean), [NCG.Paper.fixedPriceStrict](NCG/Paper.lean) |
| Joint growth of welfare ratio and strict swap diameter | [NCG.Paper.growth](NCG/Paper.lean) |
| General graph criterion with balance and margin, Proposition 2.2 | [NCG.sufficientWithMargin](NCG/Margin.lean) |
| Concrete graph over every presentation of the field | [NCG.Paper.flagsWithMargin](NCG/Revision.lean) |
| Positive budgets for every real penalty $M\ge n^2$, Corollary 5.2 | [NCG.Paper.positiveBudgetsWithMargin](NCG/MarginFlags.lean) |

For the budget game, read [BudgetWitness and Budget.Penalty.Result](NCG/BudgetPenalty.lean).
The budgets are the purchase counts in the priced profile. Each is
$\lfloor(d-1)/2\rfloor$ or $\lceil d/2\rceil$. The optimum diameter is two and
the strict witness has diameter $2k$. A worst weak equilibrium is also shown
to exist. It can differ from the strict witness.

## The revised proof

The guide is available as [PDF](docs/SUM_Lean_Verification_v3.pdf) and
[LaTeX](docs/SUM_Lean_Verification_v3.tex). The numbering follows the
16 December 2026 manuscript with the positive-budget section enabled.

1. [Incidence.lean](NCG/Incidence.lean) proves both backward trace rules, the
   common-line assertion, coverage, the equivalence in (12), and the overlap bound.
2. [ForcedStep.lean](NCG/ForcedStep.lean) identifies a unique first step with
   the line condition (13). [ExactCount.lean](NCG/ExactCount.lean) counts these
   flags using the two one-dimensional extensions. For each fixed first step
   there are exactly $q^{k(2k-1)}$ forced destinations. The proof counts
   destinations even if several continuations reach the same one.
   [FirstStepProduct.lean](NCG/FirstStepProduct.lean) also proves the formula
   for the number of possible first steps to a given destination.
3. [NewTransfer.lean](NCG/NewTransfer.lean) proves both identities in (11)
   and derives the order bound from disjoint sets of forced destinations.
   [NCG.Paper.sharpFlags](NCG/Revision.lean) gives all five estimates in Lemma 5.1,
   including the constants $1-2\eta$ and $\eta+2/d$.
4. [PayerAlgorithm.lean](NCG/PayerAlgorithm.lean) assigns one payer to each
   edge by deterministic integer comparisons. [Margin.lean](NCG/Margin.lean)
   proves (8) and (9). [Revision.lean](NCG/Revision.lean) uses the algorithm
   and obtains strict equilibrium from the quantitative inequality.
5. [Paper.lean](NCG/Paper.lean) applies this construction to prime powers and
   derives the asymptotic statements. [Joint.lean](NCG/Joint.lean) exposes the
   combined result in terms of Mathlib graphs and costs.

The previous averaging proof is preserved as `NCG.finiteConstructionByAveraging`.
[Audit.lean](Audit.lean) checks that the eight main proof paths use the revised
arguments. The [v2 guide](docs/SUM_Lean_Verification_v2.pdf) describes the
previous version. [Extensions.lean](NCG/Extensions.lean) retains additional
ownership and budget statements.

### Running the payer algorithm

`NCG.Deterministic.assign G L` accepts a decidable graph on a finite ordered
vertex type and a natural number $L$. It computes its own [distances](NCG/DistanceTable.lean)
and [decomposition](NCG/PieceTable.lean). It returns the purchases and a count of the
tentative potential entries computed in choosing orientations. The
[example](checks/Algorithm.lean) runs it on all 64 simple labelled graphs on
four vertices, checking graph preservation, ownership, balance and the entry
bound. These examples test the code. The general theorems prove the equilibrium
claims under their geometric hypotheses.

The implementation removes cycles and paths between residual leaves.
Closing each such path through the auxiliary vertex recovers the cycle
description in the manuscript. The [proof of correctness](NCG/PayerAlgorithm.lean)
and [arithmetic bounds](NCG/Potential.lean) cover at most $n^2$ pieces,
$2n^4$ tentative entries and explicit bounds on the bits of numerators,
denominators and sums. The full runtime analysis relies on inspection of
the finite loops and arithmetic. There is no formal cost model for every
bit operation of the program.

## Reproduce the checks

Install Git, Bash and Lean via elan. From a fresh checkout, run

```bash
bash verify.sh
```

This uses the pinned toolchain and Lake manifest and fetches the Mathlib
cache. Allow several gigabytes. The script builds both module trees, runs
the audit and executable test, and invokes Lean's kernel replay tool.
For an additional replay of the entire import closure in an empty Lean
environment, run `bash verify.sh --fresh`. This extra step uses the same
kernel and can take considerably longer. A minimal build of the combined
statement is `lake build NCG.Joint`.

[Audit.lean](Audit.lean) is separate from the proofs. It checks every local
declaration, including private and generated declarations. It rejects local
axioms, unsafe declarations and any transitive axiom outside `propext`,
`Classical.choice` and `Quot.sound`. It also follows dependencies of compiled
proofs to check the route described above. Reading the definitions remains
essential for matching a machine-checked statement to the intended game.

The [clean build](checks/base-build.txt) and [verification log](checks/verification.txt)
use the [pinned sources](checks/provenance.txt) with a local Lake package
override. Leave `NCG_LOCAL_PACKAGES` unset for normal use. The 19 linter
warnings come from the unmodified upstream file `DegreeDiameter/CompletionCount.lean`.
The NCG modules build without warnings. No precompiled project files are included.

For the optional interface tests, run these after building.

```bash
python3 checks/statement_tests.py
python3 checks/budget_tests.py
python3 checks/revision_tests.py
```

The [ten original](checks/statement-tests.txt), [four budget](checks/budget-tests.txt)
and [nine revised](checks/revision-tests.txt) tests change one detail at a time
in memory. A rejection means the proof no longer fits that altered statement.
A weaker altered claim can still be mathematically true.

## Attribution and source integrity

The graph is the polarity quotient of Isham, Lakhotia, Monroe and Petrini,
built from the compatibility graph of Cames van Batenburg and Korsky.
The ten Lean source files under [DegreeDiameter/](DegreeDiameter/) are
byte-for-byte copies from the latter authors'
[Lean development](https://github.com/woutercvb/wewantmoore/tree/d59bd80ea93fabb9faf769e790ab47692645e022).
We use their flag definitions and completion results. The [license](DegreeDiameter/LICENSE)
and [file-by-file attribution](THIRD_PARTY.md) are included. The root
`DegreeDiameter.lean` groups the copied modules. The Lean sources for the
network creation game were generated with AI assistance.

Run `sha256sum -c SHA256SUMS` to check the source, build configuration,
documentation and verification logs. The manifest excludes itself and Git settings.
