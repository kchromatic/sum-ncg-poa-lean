# The Price of Anarchy of the Sum Network Creation Game Is Not Constant

**Paper authors**  
Morteza Alimi, Davide Bilò, Hans Gawendowicz and Pascal Lenzner

**[Read the paper (PDF)](paper/SUM_NCG_PoA_2026-12-16.pdf)** · Authors’ preprint · 16 December 2026

**Lean 4.32.2 · Formalization 5.0**

For infinitely many $n$, there is a strict Nash equilibrium of the sum network
creation game whose social cost is $\Omega(\sqrt{\log n/\log\log n})$ times the
optimum. One strategy profile works throughout a closed interval of prices.
Its graph is also a strict sum swap equilibrium. The same profile gives an
unbounded price of anarchy in the positive-budget game with diameter as
the social objective.

[Read the joint theorem](NCG/Joint.lean) ·
[Read the running-time theorem](NCG/Time/Runtime.lean) ·
[Open the proof guide](docs/SUM_Lean_Verification_v5.pdf) ·
[Open the running-time guide](docs/SUM_Lean_Runtime_v5.pdf) ·
[Reproduce the checks](#reproduce-the-checks)

**Terminology in v5.** The manuscript and Lean development now use *agent*
for a participant and *buyer* for an endpoint that buys a link. In the
formalization, [`NCG.MathlibGame.agentCost`](NCG/DeviationsBridge.lean)
gives an agent's cost and [`NCG.Time.buyer`](NCG/Time/Program.lean) computes
the purchases. This revision renames identifiers and modules and updates
the documentation. The mathematical statements, proofs and algorithm are
unchanged up to renaming. See the [source comparison and manuscript
hash](checks/provenance.txt).

## What the proof says

Start with the definitions of [network, cost, social cost and price of
anarchy](NCG/Statement.lean). An agent can replace their entire purchase set.
If $v\in S_u$, agent $u$ is a buyer of the link $uv$. Both endpoints
may buy the same link. Each then pays for it, and the graph still contains
only one edge. The constructed profile assigns exactly one buyer per edge.
Extended graph distance is infinite between components. The comparison profile
minimizes social cost over all valid profiles.

[NCG.Statement.joint](NCG/Joint.lean) states Theorems 1.1 and 1.4, the balance
of purchases, equation (9) and Corollary 5.2 together. The profile is quantified
before the price, the deviating agent, the replacement set and the budget
penalty. For every legal replacement $A$ by agent $u$, it gives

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
| Deterministic polynomial-time assignment, Lemma 2.3 | [NCG.Time.polynomial_buyers](NCG/Time/Runtime.lean) |
| Exact cost polynomial, packet size and bound in input bits | [NCG.Time.matrix_certificate](NCG/Time/Runtime.lean) |
| Concrete graph over every presentation of the field | [NCG.Paper.flagsWithMargin](NCG/Revision.lean) |
| Positive budgets for every real penalty $M\ge n^2$, Corollary 5.2 | [NCG.Paper.positiveBudgetsWithMargin](NCG/MarginFlags.lean) |

For the budget game, read [BudgetWitness and Budget.Penalty.Result](NCG/BudgetPenalty.lean).
The budgets are the purchase counts in the priced profile. Each is
$\lfloor(d-1)/2\rfloor$ or $\lceil d/2\rceil$. The optimum diameter is two and
the strict witness has diameter $2k$. A worst weak equilibrium is also shown
to exist. It can differ from the strict witness.

## Reading the proof

The numbering follows the 16 December 2026 manuscript with the
positive-budget section enabled.

* Mathematical proof guide ([PDF](docs/SUM_Lean_Verification_v5.pdf),
  [LaTeX](docs/SUM_Lean_Verification_v5.tex))
* Running-time guide ([PDF](docs/SUM_Lean_Runtime_v5.pdf),
  [LaTeX](docs/SUM_Lean_Runtime_v5.tex))
* [Formal verification paragraph for the manuscript](docs/FormalVerification_v5.tex)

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
4. [BuyerAlgorithm.lean](NCG/BuyerAlgorithm.lean) assigns one buyer to each
   edge by deterministic integer comparisons. [Margin.lean](NCG/Margin.lean)
   proves (8) and (9). [Revision.lean](NCG/Revision.lean) uses the algorithm
   and obtains strict equilibrium from the quantitative inequality.
5. [Paper.lean](NCG/Paper.lean) applies this construction to prime powers and
   derives the asymptotic statements. [Joint.lean](NCG/Joint.lean) exposes the
   combined result in terms of Mathlib graphs and costs.

The previous averaging proof is preserved as `NCG.finiteConstructionByAveraging`.
[Audit.lean](Audit.lean) checks eight proof paths for the mathematical
results and four for the running-time analysis. [Extensions.lean](NCG/Extensions.lean)
includes further results about the choice of buyers and budgets.

### Running the buyer algorithm

`NCG.Deterministic.assign G L` accepts a decidable graph on a finite ordered
vertex type and a natural number $L$. It computes its own [distances](NCG/DistanceTable.lean)
and [decomposition](NCG/PieceTable.lean). It returns the purchases and a count of the
tentative potential entries computed in choosing orientations. The
[example](checks/Algorithm.lean) runs it on all 64 simple labelled graphs on
four vertices, checking graph preservation, one buyer per edge, balance
and the entry bound. These examples test the code. The general theorems prove the equilibrium
claims under their geometric hypotheses.

The implementation removes cycles and paths between residual leaves.
Closing each such path through the auxiliary vertex recovers the cycle
description in the manuscript. The [proof of correctness](NCG/BuyerAlgorithm.lean)
and [arithmetic bounds](NCG/Potential.lean) cover at most $n^2$ pieces,
$2n^4$ tentative entries and explicit bounds on the bits of numerators,
denominators and sums.

### Complete running time in the bounded-array model

The executable [`NCG.Time.buyer`](NCG/Time/Program.lean) has a fixed program tree for
every order. Its only input is a Boolean square matrix indexed by `Fin n`.
A true output entry at $(u,v)$ says that $u$ buys the link to $v$.
[Runtime.lean](NCG/Time/Runtime.lean) gives three entry points.

* `NCG.Time.matrix_certificate` supplies **one** polynomial $T$ of degree
  at most 22 for all orders and all Boolean inputs. Execution costs exactly
  $T(n)$ model units. For $n\ge1$ this is at most $7{,}678{,}306{,}039{,}040 \cdot N^{11}$ for the $N=n^2$ input bits. Both matrices have lossless
  encodings in $N$ bits. The coefficient and exponent are intentionally loose.
* `NCG.Time.execute_agrees` proves that every output bit agrees with the
  purchases of `NCG.Deterministic.assign` supplied with the actual positive
  diameter of the connected simple graph. The timed program computes that
  diameter. The two counters have different meanings.
* `NCG.Time.polynomial_buyers` proves the runtime bound and, under
  Proposition 2.2, one buyer per edge, balance, the union test, the
  quantitative margin and strict equilibrium for that output. The private
  lower bound forces the stated diameter to be attained.

[Language.lean](NCG/Time/Language.lean) specifies the finite instruction set.
[Machine.lean](NCG/Time/Machine.lean) charges subprograms, both conditional
branches, materialized sweeps and every bounded loop iteration, including
padding. [Scans.lean](NCG/Time/Scans.lean) and [Lookup.lean](NCG/Time/Lookup.lean)
supply explicit passes with proved visit counts. The operand and result
widths determine [prices](NCG/Time/Prices.lean). [Registers.lean](NCG/Time/Registers.lean)
relates executed operations to the binary adder, multiplier, packet scan
and partial-sum bounds. [Execution.lean](NCG/Time/Execution.lean),
[Polynomial.lean](NCG/Time/Polynomial.lean) and [Degree.lean](NCG/Time/Degree.lean)
verify the operational semantics, polynomial identity and degree bound.
[Agreement.lean](NCG/Time/Agreement.lean) connects the output to the game.

This is a running-time proof for a specified abstract machine. The fees
conservatively price instructions. No claim is made about CPU time, the
Lean compiler, or the native cost of evaluating the original Finset code.
Constructing the flag graph from field parameters is outside Lemma 2.3.
The graph is the input.

## Reproduce the checks

Install Git, Bash and Lean via elan. From a fresh checkout, run

```bash
bash verify.sh
```

This uses the pinned toolchain and Lake manifest and fetches the Mathlib
cache. Allow several gigabytes. The script builds both module trees, runs
the audit and both executable tests, and invokes Lean's kernel replay tool.
For an additional replay of the entire import closure in an empty Lean
environment, run `bash verify.sh --fresh`. This extra step uses the same
kernel and can take considerably longer. A minimal build of the combined
statement is `lake build NCG.Joint`. To check the running-time development
alone, run `lake build NCG.Time.Runtime`. The [runtime test](checks/RuntimeExample.lean)
uses an intentionally eager interpreter. Allow time for the exhaustive
three-vertex comparisons. For a further test in which the assignment
must reverse a piece, run
`lake env lean -DwarningAsError=true checks/Star.lean`.
The [star test](checks/star-test.txt) compares all 16 output entries.
The interpreter is designed for verification and can be slow even on these
small examples.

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
python3 checks/time_tests.py
```

The [ten original](checks/statement-tests.txt), [four budget](checks/budget-tests.txt),
[nine revised](checks/revision-tests.txt) and [six running-time](checks/time-tests.txt) tests change one detail at a time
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

Run `sha256sum -c SHA256SUMS` to check the paper, Lean sources, build
configuration, documentation and verification logs. The manifest excludes itself and Git settings.
