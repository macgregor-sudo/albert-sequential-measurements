# On sequential ideal measurements in the exceptional Jordan algebra

The `albert-sequential-measurements` Lean 4 development accompanies [version 4 of the paper of the same title](https://hexagonmath.org/abs/2611.00620v4),
dated 24 December 2026. The PDF and TeX source of version 4 are attached to the [v3.0.2 release](https://github.com/macgregor-sudo/albert-sequential-measurements/releases/tag/v3.0.2).
The Lean code is that of release v3.0.1. This release revises the comments and documents to follow version 4 of the paper.
The software and the paper have separate version numbers.

The paper asks whether ideal yes–no tests on the Albert algebra can be reproduced by projective
measurements with fixed orthogonal projections and Lüders updates on a real, complex
or quaternionic Hilbert space. The answer for all sequences depends on whether the
tested atoms generate the Albert algebra.

The Albert algebra `J` is the 27-dimensional real Jordan algebra of Hermitian three-by-three
octonionic matrices. An atom is an idempotent of trace one. Its ideal test updates a state
by the Lüders rule in Jordan form. The probability of a word, a sequence of tests and answers,
is the trace of the resulting unnormalized state. Each test in a word is also called a press, after
the buttons in the paper's introduction, so the length of a word is its number of presses. The maximally mixed state is `e/3`, with
`e` the unit of `J`.

Three atoms always admit a qutrit model. For four atoms a polynomial in thirteen traces
decides generation. From the maximally mixed state, a twelve-dimensional complex model
matches every word through six presses even for a generating quadruple. For every generating
quadruple, seven presses suffice to exclude all the models specified below.

## Compared theorems

[Challenge](src/Challenge.lean) states the fifteen theorems over Mathlib.
[Solution](src/Solution.lean) proves them using the development and the matching definitions
in [ChallengeDefs](src/ChallengeDefs.lean). The program Comparator checks that the statement proved is
the one in `Challenge.lean`, that the proof uses only the permitted axioms, and that the Lean kernel accepts it.
The names below are in the namespace `AlbertChallenge`, in the order of
[comparator.json](comparator.json). A sequential projective representation, below simply a
representation, uses orthogonal projections and a state on a real, complex or quaternionic Hilbert
space, with each word evaluated on the product
$Q_1\cdots Q_m\cdots Q_1$ of its outcome projections in chronological order and back.
Where specified, an algebraic model uses self-adjoint idempotents and a positive
normalized real-linear functional invariant under the involution on a real unital star algebra.

### Generation

**`no_representation_of_generates`.** Let a finite family of atoms generate `J`.
For any initial element of `J`, no real, complex or quaternionic
representation or algebraic model matches the word values computed in `J` on all words. The carrier (the underlying set) of the Hilbert space or algebra may lie in any of the universes, the levels into which Lean sorts types. In this theorem and in
`least_separating_length`, the real and complex cases are expressed uniformly over scalar types
with Lean’s `RCLike` structure.

### Six and seven presses

**`seven_steps_exclude`.** For a generating quadruple of atoms, no real, complex or quaternionic
representation or algebraic model matches all words of length at most seven
that begin with yes on test 0 (test $A$ of the paper) from `e/3`. No such model matches all words of length at most
six from the atom of test 0. The carrier universe is arbitrary.

**`six_step_model`.** For a generating quadruple of atoms, a representation
on complex dimension twelve matches every word of length at most six from `e/3`.

**`least_separating_length`.** For a generating quadruple of atoms, seven is the minimum
separating word length: no real, complex or quaternionic representation matches all words of length at most seven from `e/3`, and for length six there is one. The carriers here lie in Lean’s lowest universe,
`Type`. The proof library has the same result for Hilbert spaces in every universe.

### The four-point invariant

Four atoms have thirteen traces, written here with the Jordan product $\circ$. They are the six
transition probabilities $\mathrm{tr}(p_i\circ p_j)$, also called overlaps, the four shape
invariants $\mathrm{tr}((p_i\circ p_j)\circ p_k)$ and the three double-pair traces
$\mathrm{tr}((p_i\circ p_j)\circ(p_k\circ p_l))$. The four-point invariant is a polynomial in
these thirteen numbers.

**`fourPoint_criterion`.** For any four atoms, the four-point invariant is nonnegative.
It is positive exactly when the atoms generate `J`.

**`quadrupleS_spec`.** The four entries of [the rational quadruple S](src/ChallengeDefs.lean#L345), the example
in the paper's proof of Corollary 4.12, are atoms and their invariant is `1/5832`.

**`three_atoms`.** Three atoms cannot generate `J`. For each initial Albert state, a
representation on complex dimension three reproduces every word of their tests.

**`zero_invariant_model`.** For four atoms of invariant zero, each initial Albert state has
a representation on complex dimension six that reproduces every word.

### Speciality and primitive idempotents

**`albert_criterion`.** For any finite family of atoms, each of these conditions is equivalent
to the family generating a proper unital Jordan subalgebra.

- A unital Jordan subalgebra containing the atoms admits an injective unital Jordan homomorphism into the complex Hermitian matrices of some positive finite size.
- One family of orthogonal projections on complex dimension six or twenty-four serves every
  Albert state. For each state there is a density operator giving all the word probabilities.
- For some Albert state, a real, complex or quaternionic representation or
  algebraic model with carrier in `Type` matches every word.

**`isAtom_iff_primitive`.** An element of `J` is an atom exactly when it is a nonzero idempotent
that cannot be expressed as the sum of two nonzero idempotents with zero Jordan product.

### Tetrahedron relations and the probability margin

**`tetrahedron_identity` (Theorem 4.9).** On a complete real Hilbert space, let four
bounded idempotent endomorphisms satisfy the corner relations (R1), (R2) and (R3) of the paper (Lemma 4.7), as listed
in `CornerRelationsAtOrder` for four distinct ordered indices, of which the first is the base. Each relation says that
an expression in the other endomorphisms, multiplied by one endomorphism on both sides, is a real multiple of that one.
The scalars that stand for the overlaps and the shape invariants are symmetric in their indices. Assume the base endomorphism is
nonzero and all off-diagonal overlaps are positive. Then the tetrahedron statistic, the function of
the scalars of all three relations in equation (4.9) of the paper, is zero. The theorem in the paper takes the endomorphisms to be orthogonal projections.

**`tetrahedron_trace_identity` (Proposition 4.10).** Take real variables in
place of the thirteen traces: six positive off-diagonal overlaps, symmetric in their indices, four shape
invariants, encoded by a symmetric function of three indices, and three double-pair traces. For every
permutation of the four vertices the tetrahedron statistic times the product of the six overlaps
equals the four-point invariant, as a polynomial in those thirteen variables.

**`albert_jordan_hom_eq_zero` (Corollary 4.12).** Let the target be a real associative algebra,
with a compatible real scalar action and with or without a unit. Every real-linear map from
`J` to that algebra which carries the Jordan product to the symmetrized target product is zero.

**`positive_seven_step_margin` (Theorem 5.1(b)).** For each quadruple of atoms with positive
invariant there is a positive constant independent of the model. Every real, complex or
quaternionic representation, in any carrier universe, differs from the word probability in `J` by at least
this constant on some word of length at most seven that begins with yes on test 0, with the
probabilities in `J` taken from `e/3`. The compared statement gives a constant for each carrier universe. The library
theorem [`uniformSevenMargin_physical_witness`](src/Assembly/UniformSevenMargin.lean#L321), which is not compared,
gives one constant for all of them.

**`seven_steps_every_state` (Corollary 5.3).** For four atoms with positive invariant, from
each Albert state no real, complex or quaternionic representation in any
carrier universe matches all words of length at most seven whose first outcome is yes.
The first test may vary across those words. From `e/3`, a representation in complex
dimension twelve matches every word through six presses.

## Sketch of proof

The Lean proof takes a model that matches every word, either a representation or an
algebraic model. The products of its projections along words span a real vector
space, the word space. The model state gives a positive form on it, whose null
subspace is a left ideal. Matching the word probabilities in `J` gives a Jordan
homomorphism from the subalgebra generated by the tested atoms into the linear
endomorphisms of the quotient of the word space by the null subspace, and it sends
the unit to the identity. No completion and no inner product on the quotient is
used, which is why algebraic models are covered. If the atoms generate the Albert
algebra, this map is zero by the zero-homomorphism theorem (Corollary 4.12, Albert's theorem): every real-linear Jordan homomorphism
from `J` to a real associative algebra is zero. But the identity of the
quotient is not zero. In a proper subalgebra a complex matrix
embedding carries the Lüders updates over, and for each state of `J` a density operator
gives the same word probabilities.

In the four-atom normal form, the four-point invariant is the squared norm of an octonionic
associator times nonnegative factors. The prescribed seven-press words imply relations
that hold after short words of earlier answers, called histories. Those relations fix the Gram matrix of twenty-eight yes histories, words whose outcomes are all yes.
Three linear combinations have a negative Gram determinant, which excludes a
representation.

Exact exclusion alone would allow models whose errors tend to zero. The Lean proof
fixes a generating quadruple and compares the probabilities from `e/3` on the reduced words, those with no two consecutive answers of one test, of
length at most seven beginning with yes on test 0. Each word probability depends on
finitely many values of the state on products of the projections. The families of such
values, over all products, that come from algebraic models form a compact set. The maximum
absolute error on these words is continuous on that set and attains its minimum there. A minimizing family gives an algebraic model. If the minimum were zero,
word reduction would give agreement on every word of length at most seven beginning
with yes on test 0, contradicting exact exclusion. The proof gives no explicit value
for the margin.

From an arbitrary initial state the yes outcome of test 0 may have probability zero,
so the proof cannot always condition on it. For a generating quadruple, each state
gives some tested atom strictly positive yes probability. The proof conditions on that outcome and relabels its test
as test 0. The remaining six presses then start from the corresponding atom, where
the six-press exclusion from an atom applies.

For a generating quadruple, the six-press construction chooses two quaternionic
quadruples sharing its six transition probabilities and four shape invariants. One mixture
weight averages their three double-pair traces to those of the generating
quadruple. For these quadruples, the same mixture weight gives
every word probability through six presses from the maximally mixed state.
The two complex six-dimensional blocks give the twelve-dimensional model.
[Short-word mixture identity](src/MatchingModels/UniversalSixAffinity.lean#L1982)

The library also proves the statement at the end of Appendix C of the paper, which is not among the fifteen comparisons. For four atoms with positive
invariant and each fixed sequence of seven tests, one representation on complex dimension twelve matches, from `e/3`, all the
answers on that sequence and every word through six presses. This is
[`prop_cer_schedule_a`](src/ScheduleMatchingAffinity.lean#L342). The representation depends on the sequence, so this does not
contradict the exclusion at seven presses.

## Detailed proof outline

- [Bridge.Albert](src/Bridge/Albert.lean) and [Bridge.Models](src/Bridge/Models.lean)
  transport the word probabilities in `J` and the real, complex and quaternionic representations to the
  common algebraic comparison. [AlbertExceptionality](src/AlbertExceptionality.lean)
  gives the zero-homomorphism theorem.
- [CoreResults](src/CoreResults.lean) gives entry points for the generation
  criterion and the four-point invariant.
  [TetrahedronHilbert](src/TetrahedronHilbert.lean) derives the zero statistic from the corner relations in a real Hilbert space.
- The [compared exclusion](src/Bridge/Seven.lean#L54) reduces the exclusion of representations and algebraic models
  to an [algebraic exclusion for both initial states](src/Uniform/Main.lean#L167-L188).
  From `e/3`, [conditioning on the first yes](src/LengthSeven/TableValues.lean#L246)
  gives the short-history relations. The proof matches the resulting Gram entries
  to an [explicit comparison form](src/LengthSeven/ComparisonForm/Main.lean#L216)
  and [shows that the Gram matrix is not positive semidefinite](src/LengthSeven/NegativeVectors/Conclusion.lean#L60).
- The paper's Lemmas 5.5–5.8 have formal counterparts for the
  [walk reduction](src/LengthSeven/ShortHistoryReduction.lean), the
  [octonionic comparison form](src/OctonionicWalkComparison.lean), the
  [history Gram identity](src/OctonionicWalkGram.lean#L168) and the
  [three vectors with negative Gram determinant](src/OctonionicWalkGram.lean#L181).
- [MatchingModels](src/MatchingModels) constructs the six-press model.
  [Bridge.VersionThreeWordBounds](src/Bridge/VersionThreeWordBounds.lean)
  carries the uniform probability margin and the arbitrary-state exclusion to
  the compared statements.
- The exclusion for all words uses the [quotient of the word space](src/CyclicWordQuotient.lean),
  the [Jordan homomorphism into its endomorphisms](src/GeneratedCyclicReconstruction.lean)
  and the [resulting contradiction](src/AlgebraicProjectiveNoGo.lean).
  The [families of state values form a compact set](src/MomentTopology.lean#L122-L129),
  on which the [maximum error attains a positive minimum](src/Assembly/UniformSevenMargin.lean#L112-L144). The exclusion from every
  state [chooses an atom of positive probability, conditions and relabels](src/LengthSeven/EveryState.lean#L124).

## Correspondence with the paper

The [coverage table](docs/CORE-V3-COVERAGE.md) maps all 45 numbered items
of version 4 and records restrictions of scope. It keeps the file name of the version 3 table, the name
by which Appendix D of the paper cites it. The [theorem map](docs/THEOREM-MAP.md),
[statement guide](docs/STATEMENTS.md) and [declaration index](docs/DECLARATIONS.tsv)
give declaration and source locators. The [proof path](docs/PROOF-PATH.md)
describes the main arguments.

In the Lean comments, *native* usually means stated for the coordinate model `Albert` of the Albert
algebra defined in this package. Some supporting modules formalize results of version 2 of the paper or of its companion
paper, *Finite certificates for sequential measurements in the exceptional Jordan algebra*, whose LaTeX source is in
the source archive of version 2. The files that cite those papers say so.
Labels such as `thm:cer:seven` in the comments are LaTeX labels of these sources.

## Verification

The Comparator configuration selects fifteen statements and permits
`propext`, `Classical.choice` and `Quot.sound`. The manual workflow for Palomar, a registry of Lean packages,
runs statement comparison and the Lean and independent kernel checks of
its pinned verifier. The repository's project axiom audit covers built
source modules. Release v2.0.0 has a separate verification record
in the [replay guide](docs/REPLAY.md#recorded-results).
This version pins Lean `v4.36.0` and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Check it yourself

From the root of the checkout, using the pinned toolchain:

```sh
lake exe cache get
lake build
python3 tools/audit_project_axioms.py
python3 tools/audit_project_axioms.py --negative-control
python3 tools/replay_comparator.py /path/to/output-directory
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The negative
control is a run that must be rejected: it uses the intentional `sorry` placeholders in the Challenge. The Comparator
script needs `leanexport` and Comparator in the Lake environment. The
[replay guide](docs/REPLAY.md) describes the current checks. The
[v2.0.0 replay guide](https://github.com/macgregor-sudo/albert-sequential-measurements/blob/10e5ca8ce341a1cb3a812569d3081005a40007c8/docs/REPLAY.md#exact-arithmetic-replays)
records the earlier certificate replays and hashes of their paper inputs.

## Attribution and earlier work

The compact-octonion and Albert-algebra modules under `src/Glennie/` adapt the contributor’s
[compact Albert recognition package](https://github.com/macgregor-sudo/compact-albert-recognition/tree/40d3b344180d9ddb78aaa2876873377c1e631515)
([PALOMAR-2026-10-16-000013 version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000013&version=1)). The general Jordan identities adapt
[Physlib](https://github.com/leanprover-community/physlib/tree/08a6c1b5b8e6db340547142c3f7047635128c786) (files by Tom Ole Diem, Apache-2.0).
The rank-three classification uses Hurwitz’s theorem from modules adapted from
[composition-algebras](https://github.com/ehrlich-b/composition-algebras/tree/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee) (Bryan Ehrlich, Apache-2.0,
PALOMAR-2026-08-29-000018). Precise file and declaration credits are in the [attribution ledger](docs/ATTRIBUTION.md).

Six registered packages by the same author depend on this one. No file of them is used here.

- [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes/tree/38a79db212924d3f85f38d86277330d833f8c83f),
  [PALOMAR-2026-11-27-000073 version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000073&version=1), studies eikonal cubics and Jordan frame geometry, including frames in the
  compact Albert algebra. It imports software v2.0.0 of this package.
- [finite-quantum-memory](https://github.com/macgregor-sudo/finite-quantum-memory/tree/cfa30b0baf15776a75eb6007e1189391b1891b56),
  [PALOMAR-2026-12-11-000005 version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000005&version=1), studies finite-dimensional completely positive realizations of
  functions on words. It imports v2.0.0.
- [quaternionic-mub-bound](https://github.com/macgregor-sudo/quaternionic-mub-bound/tree/12f6e508223a02fe465e4fb7f0c8e454daf720f3),
  [PALOMAR-2026-12-10-000057 version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000057&version=1), concerns mutually unbiased bases in quaternionic dimension three. It
  obtains v2.0.0 through cartan-cubic-planes and imports a module of it.
- [projective-face-lattices](https://github.com/macgregor-sudo/projective-face-lattices/tree/d78acdbe78c750816e90d13c31c9cdddbb366f3d),
  [PALOMAR-2026-12-18-000165 version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000165&version=1), concerns Hurwitz's theorem and the faces of a convex body. It imports v3.0.1.
- [cartan-cubic-rigidity](https://github.com/macgregor-sudo/cartan-cubic-rigidity/tree/1c921b988e92d1661df6d328449ff43a8aab879d),
  [PALOMAR-2026-12-20-000130 version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000130&version=1), concerns Chebyshev's problem and the rigidity of Cartan's cubics. It
  depends on v2.0.0 through cartan-cubic-planes and quaternionic-mub-bound.
- [entangled-quantum-loops](https://github.com/macgregor-sudo/entangled-quantum-loops/tree/81731d98337fcb01dcb1898badad871b6e1f6fcd),
  [PALOMAR-2026-12-23-000118 version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000118&version=1), concerns entangled quantum loops and the Cayley plane. It obtains v2.0.0
  through cartan-cubic-planes and imports modules of it.

The other registered packages by the same author are [tight-39-code](https://github.com/macgregor-sudo/tight-39-code/tree/46f01c135aacea9003435e7f1dc99b4a69568e83)
([PALOMAR-2026-10-29-000034 version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-29-000034&version=1)) and [albert-frame-triple-invariants](https://github.com/macgregor-sudo/albert-frame-triple-invariants/tree/dd06ef5d423a0e4a5d814d2c221e999b98887ee1)
([PALOMAR-2026-09-13-000001 version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-09-13-000001&version=1)); [formalization.yaml](formalization.yaml) describes their relation to this package and
lists related work by other authors on Jordan algebras and sequential products.

This package has two earlier registered versions, both under PALOMAR-2026-11-27-000005.
[Version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=1) ([source](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/10e5ca8ce341a1cb3a812569d3081005a40007c8))
is software v2.0.0, which compared twelve statements.
[Version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=2) ([source](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/4bdf2176b66678627869e7e2af8654bfb4d18685))
is software v3.0.1. It carries forward ten of the twelve and adds the two tetrahedron comparisons,
the zero-homomorphism theorem, the uniform seven-press margin and the seven-press
exclusion from every Albert state. The two not carried forward are `linear_separator_of_generates`, the finite
separating inequality, and `quadrupleM_spec`, the sharp maximum of the invariant. Both remain in v2.0.0. The present release, v3.0.2, has the same Lean code as v3.0.1,
the same fifteen compared statements and the same Lean and Mathlib pins.

## Citation and licence

Cite this software using [CITATION.cff](CITATION.cff). The contributor is Robert R. MacGregor,
[ORCID 0009-0003-1734-8054](https://orcid.org/0009-0003-1734-8054). The code is
[Apache-2.0](LICENSE). The papers carry CC BY 4.0.

Versions 3 and 4 of the paper omit some results of version 2. They remain in
[version 2 of the paper](https://hexagonmath.org/abs/2611.00620v2) and in
[software release v2.0.0](https://github.com/macgregor-sudo/albert-sequential-measurements/releases/tag/v2.0.0).

Robert R. MacGregor directed the work. The text, mathematics and original Lean code were prepared with Claude (Fable 5.2, Opus 5.5), GPT (Astra 6.2, Sol 6.2) and Gemini 4 (Carbon, Hydrogen).
Claude Opus 5.6 revised the comments and documents for this version and changed no Lean code.
The [attribution ledger](docs/ATTRIBUTION.md) credits the sources of adapted code.
