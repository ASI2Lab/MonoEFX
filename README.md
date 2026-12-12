# MonoEFX

**Complete EFX for monotone valuations with up to four extra goods.** This repository formalizes the main existence theorem of *The Exact Threshold for EFX with Monotone Valuations* in Lean 4.

[中文说明](README.zh-CN.md) · [Statement](EFX/Spec.lean) · [Proof](EFX.lean) · [Single-file proof](standalone/EFXMonotone.lean) · [Cross-checks](crosscheck/README.md)

## The theorem

For every $n \ge 1$ and $0 \le m \le n + 4$, any $n$ agents with nonnegative monotone valuations on $m$ indivisible goods admit a complete EFX₀ allocation. Every good belongs to exactly one agent. Bundles may be empty. For every observer $i$, agent $j$ and good $g \in X_j$,

$$
v_i(X_i) \ge v_i(X_j \setminus \{g\}).
$$

The inequality applies even when removing $g$ leaves the value of the bundle unchanged. Ties are allowed, and valuations need not be additive.

The main theorem is `EFX.monotone_four : EFX.Statement`. It concerns existence. The algorithm's running time, its query bounds and the counterexamples cited in the paper are outside the scope of this formalization.

## Verify the proof

The repository pins Lean 4.32.0 and Mathlib in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). With Elan, Git, Bash and Python 3 installed, run the following commands from the repository root.

```sh
lake exe cache get
bash verify.sh
```

The script checks that the single-file proof matches the modules, compiles it with trust level zero, audits the axiom dependencies and replays its declarations with Lean's `leanchecker`. The expected last line is `Lean kernel replay passed.` See the [replay log](verification/replay.txt).

## Check the statement independently

```sh
lake build EFX
lake env lean -t0 Audit.lean
lake env lean -t0 -R crosscheck -o .lake/build/lib/lean/SpecOnly.olean crosscheck/SpecOnly.lean
lake env lean -t0 -R crosscheck crosscheck/Confirm.lean
```

[SpecOnly.lean](crosscheck/SpecOnly.lean) first checks that the existence theorem is out of scope. It then proves an equivalent formulation that assigns each good a unique owner. A two-good test distinguishes EFX₀ from a condition that only checks positive marginal values.

[Confirm.lean](crosscheck/Confirm.lean) imports the proof, applies the equivalence, audits the 27 project modules and traces the main theorem to its key lemmas. The [recorded audit](crosscheck/run.txt) found only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.
