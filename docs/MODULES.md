# Modules

| Part of the development | Entry points |
| --- | --- |
| Compared statements and proofs | [Challenge](../src/Challenge.lean), [ChallengeDefs](../src/ChallengeDefs.lean), [Solution](../src/Solution.lean), [Bridge](../src/Bridge) |
| Geometry and word probabilities | [Octonion coordinates](../src/Defs.lean), [Albert word laws](../src/NativeAlbertLaws.lean), [three and four atoms](../src/ThreeAtomAndFourPoint.lean), [thirteen traces](../src/ThirteenTracesAndAform.lean) |
| Projective models and the all-word obstruction | [Cyclic representation](../src/CyclicHilbertModel.lean), [reconstructed Jordan map](../src/GeneratedCyclicHilbertMap.lean), [Albert's theorem](../src/AlbertExceptionality.lean) |
| Tetrahedron and length seven | [Tetrahedron identity](../src/TetrahedronHilbert.lean), [walk reduction](../src/LengthSeven/ShortHistoryReduction.lean), [comparison form](../src/OctonionicWalkComparison.lean), [Gram identity and negativity](../src/OctonionicWalkGram.lean), [six-press models](../src/MatchingModels/UniversalSix.lean), [word bounds](../src/Bridge/VersionThreeWordBounds.lean) |

[CoreResults](../src/CoreResults.lean) collects principal declarations.
The [coverage table](CORE-V3-COVERAGE.md) gives the links beside each
numbered item. The library retains the modules that formalize results of version 2 of the paper and of its companion paper.
The [version 2.0.0 module inventory](https://github.com/macgregor-sudo/albert-sequential-measurements/blob/v2.0.0/docs/MODULES.md)
records their earlier names and paper references. An import of
`Pending.GlennieGeneral` from software v2.0.0 can use
`GlennieIdentity.Statements.GlennieGeneral`, which exports the same declarations.

Robert R. MacGregor directed the work. The text, mathematics and original Lean code were prepared with Claude (Fable 5.2, Opus 5.5), GPT (Astra 6.2, Sol 6.2) and Gemini 4 (Carbon, Hydrogen).
Claude Opus 5.6 revised the comments and documents for this version and changed no Lean code.
The [attribution ledger](ATTRIBUTION.md) credits the sources of adapted code.
