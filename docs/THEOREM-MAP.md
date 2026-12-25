# Compared results and their source locations

The declarations are listed in [comparator order](../comparator.json). The
[README](../README.md#compared-theorems) states their hypotheses and conclusions.
The [coverage table](CORE-V3-COVERAGE.md) maps all numbered results,
including the library results used in their proofs.

| Paper, version 4 | Result | Lean declaration |
| --- | --- | --- |
| Theorem 3.1 and Corollary 4.11 | All-word exclusion for generating atoms | [`AlbertChallenge.no_representation_of_generates`](../src/Solution.lean#L37) |
| Theorem 5.1(a) | Seven presses from the maximally mixed state, six from the first atom | [`AlbertChallenge.seven_steps_exclude`](../src/Solution.lean#L44) |
| Proposition 5.2 | A complex twelve-dimensional model through six presses | [`AlbertChallenge.six_step_model`](../src/Solution.lean#L51) |
| Theorem 5.1(a) and Proposition 5.2 | Least separating length in the lowest carrier universe | [`AlbertChallenge.least_separating_length`](../src/Solution.lean#L59) |
| Theorem 4.4(i),(iii) | Nonnegativity and the generation criterion | [`AlbertChallenge.fourPoint_criterion`](../src/Solution.lean#L71) |
| Corollary 4.12, rational quadruple in the proof | The four atoms of S and its invariant | [`AlbertChallenge.quadrupleS_spec`](../src/Solution.lean#L76) |
| Proposition 4.1 | Three atoms and a complex qutrit model | [`AlbertChallenge.three_atoms`](../src/Solution.lean#L83) |
| After Corollary 4.11 | A six-dimensional model at zero invariant | [`AlbertChallenge.zero_invariant_model`](../src/Solution.lean#L91) |
| Theorem 3.1 | The proper-subalgebra criterion | [`AlbertChallenge.albert_criterion`](../src/Solution.lean#L104) |
| Section 2, atoms | Atoms are primitive idempotents | [`AlbertChallenge.isAtom_iff_primitive`](../src/Solution.lean#L117) |
| Theorem 4.9 | Vanishing of the tetrahedron statistic | [`AlbertChallenge.tetrahedron_identity`](../src/Solution.lean#L125) |
| Proposition 4.10 | The thirteen-trace polynomial identity | [`AlbertChallenge.tetrahedron_trace_identity`](../src/Solution.lean#L139) |
| Corollary 4.12 | Albert homomorphisms into associative algebras vanish | [`AlbertChallenge.albert_jordan_hom_eq_zero`](../src/Solution.lean#L152) |
| Theorem 5.1(b) | A uniform positive seven-press margin | [`AlbertChallenge.positive_seven_step_margin`](../src/Solution.lean#L162) |
| Corollary 5.3 | Seven presses from every Albert state | [`AlbertChallenge.seven_steps_every_state`](../src/Solution.lean#L178) |

Robert R. MacGregor directed the work. The text, mathematics and original Lean code were prepared with Claude (Fable 5.2, Opus 5.5), GPT (Astra 6.2, Sol 6.2) and Gemini 4 (Carbon, Hydrogen).
Claude Opus 5.6 revised the comments and documents for this version and changed no Lean code.
The [attribution ledger](ATTRIBUTION.md) credits the sources of adapted code.
