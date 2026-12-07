# On sequential ideal measurements in the exceptional Jordan algebra

The `albert-sequential-measurements` Lean 4 development accompanies [version 3 of the paper of the same title](https://hexagonmath.org/2611.00620v3).
The PDF and TeX source for this edition are attached to the [v3.0.0 release](https://github.com/macgregor-sudo/albert-sequential-measurements/releases/tag/v3.0.0).
It asks whether ideal yes–no tests on the Albert algebra can be reproduced by projective
measurements with fixed orthogonal projections and Lüders updates on a real, complex
or quaternionic Hilbert space. The answer for all sequences depends on whether the
tested atoms generate the Albert algebra.

The Albert algebra `J` is the 27-dimensional real Jordan algebra of Hermitian three-by-three
octonionic matrices. An atom is an idempotent of trace one. Its ideal test updates a state
by the Lüders rule in Jordan form. The probability of a word, a sequence of tests and answers,
is the trace of the resulting unnormalized state. The maximally mixed state is `e/3`, with
`e` the unit of `J`.

Three atoms always admit a qutrit model. For four atoms a polynomial in thirteen traces
decides generation. From the maximally mixed state, a twelve-dimensional complex model
matches every word through six presses even for a generating quadruple. For every generating
quadruple, seven presses suffice to exclude all projective models in the classes specified below.

## Compared theorems

[Challenge](src/Challenge.lean) states the fifteen theorems over Mathlib.
[Solution](src/Solution.lean) proves them using the development and the matching definitions
in [ChallengeDefs](src/ChallengeDefs.lean).
The names below are in the namespace `AlbertChallenge`, in
[comparator order](comparator.json). A representation on a Hilbert space uses orthogonal
projections and a state, with each word evaluated on the product
$Q_1\cdots Q_m\cdots Q_1$ of its outcome projections in chronological order and back.
Where specified, an algebraic model uses self-adjoint idempotents and a positive
normalized real-linear functional invariant under the involution on a real unital star algebra.

### Generation

**`no_representation_of_generates`.** Let a finite family of atoms generate `J`.
For any initial element of `J`, no real, complex or quaternionic Hilbert-space
representation or algebraic model matches the Albert word values on all words. The carrier universe is arbitrary. In this theorem and in the least-length
comparison, the real and complex cases are expressed uniformly over scalar types
with Lean’s `RCLike` structure.

### Six and seven presses

**`seven_steps_exclude`.** For a generating quadruple of atoms, no real, complex or quaternionic
Hilbert-space representation or algebraic model matches all words of length at most seven
that begin with yes on test 0 from `e/3`. No such model matches all words of length at most
six from the atom of test 0. The carrier universe is arbitrary.

**`six_step_model`.** For a generating quadruple of atoms, a projective representation
on complex dimension twelve matches every word of length at most six from `e/3`.

**`least_separating_length`.** For a generating quadruple of atoms, seven is the least
length bound through which no projective representation over the reals, complex numbers or quaternions matches all words from `e/3`. The carriers here lie in Lean’s lowest universe,
`Type`. The universe-polymorphic Class (I) minimum is in the proof library.

### The four-point invariant

**`fourPoint_criterion`.** For any four atoms, the four-point invariant is nonnegative.
It is positive exactly when the atoms generate `J`.

**`quadrupleS_spec`.** The four entries of [the rational quadruple S](src/ChallengeDefs.lean#L343) are atoms and their
invariant is `1/5832`.

**`three_atoms`.** Three atoms cannot generate `J`. For each initial Albert state, a
projective representation on complex dimension three reproduces every word of their tests.

**`zero_invariant_model`.** For four atoms of invariant zero, each initial Albert state has
a projective representation on complex dimension six that reproduces every word.

### Speciality and primitive idempotents

**`albert_criterion`.** For any finite family of atoms, each of these conditions is equivalent
to the family generating a proper unital Jordan subalgebra.

- A unital Jordan subalgebra containing the atoms admits an injective unital Jordan homomorphism into the complex Hermitian matrices of some positive finite size.
- One family of orthogonal projections on complex dimension six or twenty-four serves every
  Albert state. For each state there is a density operator giving all the word probabilities.
- For some Albert state, a real, complex or quaternionic Hilbert-space representation or
  algebraic model with carrier in `Type` matches every word.

**`isAtom_iff_primitive`.** An element of `J` is an atom exactly when it is a nonzero idempotent
that cannot be expressed as the sum of two nonzero idempotents with zero Jordan product.

### Tetrahedron relations and the probability margin

**`tetrahedron_identity` (Theorem 4.9).** On a complete real Hilbert space, let four
bounded endomorphisms satisfy the idempotence, pair, triangle and quadruple corner identities
in `CornerRelationsAtOrder` at four distinct ordered indices. The overlap data are symmetric
and the triangle data are symmetric. Assume the base endomorphism is
nonzero and all off-diagonal overlaps are positive. The normalized tetrahedron statistic for
those corner scalars is zero. The theorem in the paper takes the endomorphisms to be orthogonal projections.

**`tetrahedron_trace_identity` (Proposition 4.10).** Take six positive off-diagonal overlaps,
symmetric in their indices, four triangle traces encoded by symmetric triangle data, and
three real double-pair traces. For every permutation of the four vertices the normalized
tetrahedron statistic times the product of the six overlaps equals the four-point trace
polynomial of those thirteen variables.

**`albert_jordan_hom_eq_zero` (Corollary 4.12).** Let the target be a real associative algebra,
with a compatible real scalar action and with or without a unit. Every real-linear map from
`J` to that algebra which carries the Jordan product to the symmetrized target product is zero.

**`positive_seven_step_margin` (Theorem 5.1(b)).** For each quadruple of atoms with positive
invariant there is a positive constant independent of the model. Every real, complex or
quaternionic Hilbert-space representation, in any carrier universe, differs from the Albert probability by at least
this constant on some word of length at most seven that begins with yes on test 0, with the
Albert probabilities taken from `e/3`.

**`seven_steps_every_state` (Corollary 5.3).** For four atoms with positive invariant, from
each Albert state no real, complex or quaternionic Hilbert-space representation in any
carrier universe matches all words of length at most seven whose first outcome is yes.
The first test may vary across those words. From `e/3`, a projective representation in complex
dimension twelve matches every word through six presses.

## Sketch of proof

Take a model that matches every word, either a Hilbert-space representation or an
algebraic model. The products of its projections along histories span a real vector
space, the word space. The model state gives a positive form on it, whose null
subspace is a left ideal. Matching the Albert word probabilities gives a Jordan
homomorphism from the subalgebra generated by the tested atoms into the linear
endomorphisms of the quotient of the word space by the null subspace, and it sends
the unit to the identity. No completion and no inner product on the quotient is
used, which is why algebraic models are covered. If the atoms generate the Albert
algebra, the zero-homomorphism theorem makes this map zero, but the identity of the
quotient is not zero. In a proper subalgebra a complex matrix
embedding transports the updates, and density operators implement the transported
state functionals.

In the four-atom normal form, the trace polynomial is the squared norm of an octonionic
associator times nonnegative factors. The prescribed seven-press words imply relations
on short histories. Those relations fix the Gram matrix of twenty-eight all-yes histories.
Three linear combinations have a negative Gram determinant, which excludes a
Hilbert-space representation.

Exact exclusion alone would allow models whose errors tend to zero. For a fixed
generating quadruple, compare the probabilities from `e/3` on the reduced words of
length at most seven beginning with yes on test 0. Each word probability depends on
finitely many projection moments. The maximum absolute error on these words is
continuous on the compact set of admissible all-word moment families and attains its
minimum there. A minimizing family gives an algebraic model. If the minimum were zero,
word reduction would give agreement on every word of length at most seven beginning
with yes on test 0, contradicting exact exclusion. The proof gives no explicit value
for the margin.

From an arbitrary initial state the yes outcome of test 0 may have probability zero,
so the proof cannot always condition on it. For a generating quadruple, each state
gives some tested atom strictly positive yes probability. The proof conditions on that outcome and relabels its test
as test 0. The remaining six presses then start from the corresponding atom, where
the six-press exclusion from an atom applies.

For a generating quadruple, the six-press construction chooses two quaternionic
quadruples sharing its six pair overlaps and four triangle traces. One mixture
weight averages their three double-pair traces to those of the generating
quadruple. For these trace-matched quadruples, the same mixture weight gives
every word probability through six presses from the maximally mixed state.
The two complex six-dimensional blocks give the twelve-dimensional model.
[Short-word mixture identity](src/MatchingModels/UniversalSixAffinity.lean#L1982)

## Detailed proof outline

- [Bridge.Albert](src/Bridge/Albert.lean) and [Bridge.Models](src/Bridge/Models.lean)
  transport the native word law and the three Hilbert-space model classes to the
  common algebraic comparison. [AlbertExceptionality](src/AlbertExceptionality.lean)
  gives the zero-homomorphism theorem.
- [CoreResults](src/CoreResults.lean) gives entry points for the generation
  criterion and the thirteen-trace polynomial.
  [TetrahedronHilbert](src/TetrahedronHilbert.lean) derives the zero statistic from the corner identities in a real Hilbert space.
- The [compared exclusion](src/Bridge/Seven.lean#L54) reduces the model classes
  to an [algebraic exclusion for both initial states](src/Uniform/Main.lean#L166-L187).
  From `e/3`, [conditioning on the first yes](src/LengthSeven/TableValues.lean#L244)
  gives the short-history relations. The proof matches the resulting Gram entries
  to an [explicit comparison form](src/LengthSeven/ComparisonForm/Main.lean#L215)
  and [excludes positive semidefiniteness](src/LengthSeven/NegativeVectors/Conclusion.lean#L60).
- The paper's Lemmas 5.5–5.8 have formal counterparts for the
  [walk reduction](src/LengthSeven/ShortHistoryReduction.lean), the
  [octonionic comparison form](src/OctonionicWalkComparison.lean), the
  [history Gram identity](src/OctonionicWalkGram.lean#L168) and the
  [negative three-vector minor](src/OctonionicWalkGram.lean#L181).
- [MatchingModels](src/MatchingModels) constructs the six-press model.
  [Bridge.VersionThreeWordBounds](src/Bridge/VersionThreeWordBounds.lean)
  carries the uniform probability margin and the arbitrary-state exclusion to
  the compared statements.
- The all-word obstruction uses the [quotient of the word space](src/CyclicWordQuotient.lean),
  the [Jordan homomorphism into its endomorphisms](src/GeneratedCyclicReconstruction.lean)
  and the [resulting contradiction](src/AlgebraicProjectiveNoGo.lean).
  The [admissible moment families form a compact set](src/MomentTopology.lean#L122-L129),
  on which the [maximum error attains a positive minimum](src/Assembly/UniformSevenMargin.lean#L112-L144). The exclusion from every
  state [chooses an atom of positive probability, conditions and relabels](src/LengthSeven/EveryState.lean#L123).

## Correspondence with the paper

The [core coverage table](docs/CORE-V3-COVERAGE.md) maps all 45 numbered items
of version 3 and records restrictions of scope. The [theorem map](docs/THEOREM-MAP.md),
[statement guide](docs/STATEMENTS.md) and [declaration index](docs/DECLARATIONS.tsv)
give declaration and source locators. The [proof path](docs/PROOF-PATH.md)
describes the main arguments.

## Verification

The Comparator configuration selects fifteen statements and permits
`propext`, `Classical.choice` and `Quot.sound`. The manual Palomar workflow
runs statement comparison and the Lean and independent kernel checks of
its pinned verifier. The repository's project axiom audit covers built
source modules. The version 2 release has a separate verification record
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
control uses the intentional `sorry` placeholders in the Challenge. The Comparator
script needs `leanexport` and Comparator in the Lake environment. The
[replay guide](docs/REPLAY.md) describes the current checks. The
[version 2 replay guide](https://github.com/macgregor-sudo/albert-sequential-measurements/blob/10e5ca8ce341a1cb3a812569d3081005a40007c8/docs/REPLAY.md#exact-arithmetic-replays)
records the earlier certificate replays and hashes of their paper inputs.

## Attribution and earlier work

The compact-octonion and Albert-algebra modules under `src/Glennie/` adapt the contributor’s
[compact Albert recognition package](https://github.com/macgregor-sudo/compact-albert-recognition/tree/40d3b344180d9ddb78aaa2876873377c1e631515)
(PALOMAR-2026-10-16-000013). The general Jordan identities adapt Physlib, and the rank-three
classification uses Hurwitz’s theorem from the adapted composition-algebra modules
(PALOMAR-2026-08-29-000018). Precise file and declaration credits are in the attribution ledger.

The separate [Cartan cubic planes formalization](https://github.com/macgregor-sudo/cartan-cubic-planes/tree/38a79db212924d3f85f38d86277330d833f8c83f)
(PALOMAR-2026-11-27-000073) studies eikonal cubics and Jordan frame geometry, including
frames in the compact Albert algebra. Its registered version imports the v2.0.0 sequential
measurements package. Earlier registered work on split Albert frame
invariants, the tight 39-point code, Jordan algebras and sequential products is listed in
[formalization.yaml](formalization.yaml).

The previous [registered sequential measurements package](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/10e5ca8ce341a1cb3a812569d3081005a40007c8)
(PALOMAR-2026-11-27-000005 v1, software v2.0.0) compared twelve statements.
Version 3 carries forward ten of them and adds the two tetrahedron comparisons,
the zero-homomorphism theorem, the uniform seven-press margin and the seven-press
exclusion from every Albert state.

## Citation and licence

Cite this software using [CITATION.cff](CITATION.cff). The contributor is Robert R. MacGregor,
[ORCID 0009-0003-1734-8054](https://orcid.org/0009-0003-1734-8054). The code is
[Apache-2.0](LICENSE). The papers carry CC BY 4.0.

Version 3 is streamlined. Further results outside the scope of the core are archived
in [version 2 of the paper](https://hexagonmath.org/2611.00620v2) and the
[matching software release](https://github.com/macgregor-sudo/albert-sequential-measurements/releases/tag/v2.0.0).

Except for attributed material, AI systems generated the text, mathematics, proofs and Lean code under Robert R. MacGregor’s direction.
