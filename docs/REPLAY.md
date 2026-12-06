# Replaying the Lean checks

Run from the root with the pinned toolchain. The Comparator script needs
`leanexport` and Comparator in the Lake environment.

```sh
lake exe cache get
lake build
python3 tools/audit_project_axioms.py
python3 tools/audit_project_axioms.py --negative-control
python3 tools/replay_comparator.py /path/to/output-directory
lake env lean tools/checks/VersionTwoPaperReferences.lean
```

The project axiom audit reads built source modules. Its negative control
uses the intentional Challenge placeholders and must fail on `sorryAx`.
The Comparator script exports `Challenge` and `Solution` for the fifteen
targets in [comparator.json](../comparator.json), prints their proof
axioms, checks the Solution and rejects Challenge used as its own solution.

The [version 2.0.0 replay guide](https://github.com/macgregor-sudo/albert-sequential-measurements/blob/v2.0.0/docs/REPLAY.md)
records the exact-arithmetic scripts and the older manuscript inputs they
read. [Corrections](CORRECTIONS.md) documents changes between the earlier
editions.

## Recorded results

Results recorded for the version 2 release: the six exact-arithmetic scripts pass; the 141 checking clients compile; the axiom audit accepts 38,148 exported declarations in 965 modules and its negative control fails on `sorryAx`; Comparator accepts `Solution` and rejects `Challenge` used as the solution.
