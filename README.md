# MonoEFX

**Complete EFX for monotone valuations with up to four extra goods.** This repository formalizes Theorem 1 of [*The Exact Threshold for EFX with Monotone Valuations*](paper.pdf) in Lean 4.

Guanyu Cui, Zihe Wang, and Zhewei Wei · [English paper (PDF, v9, 10 pages)](paper.pdf)

[中文说明](README.zh-CN.md) · [Statement](EFX/Spec.lean) · [Proof](EFX.lean) · [Single-file proof](standalone/EFXMonotone.lean) · [Cross-checks](crosscheck/README.md)

## The theorem

For every $n \ge 1$ and $0 \le m \le n + 4$, any $n$ agents with nonnegative monotone valuations on $m$ indivisible goods admit a complete EFX₀ allocation. Every good belongs to exactly one agent. Bundles may be empty. For every observer $i$, agent $j$ and good $g \in X_j$,

$$
v_i(X_i) \ge v_i(X_j \setminus \{g\}).
$$

The inequality applies even when removing $g$ leaves the value of the bundle unchanged. Ties are allowed, and valuations need not be additive.

The main theorem is `EFX.monotone_four : EFX.Statement`. It concerns existence. The algorithm's running time, its query bounds and the counterexamples cited in the paper are outside the scope of this formalization.

## Lemma 5(ii)

[Intersection.lean](EFX/Intersection.lean) proves the intersection property (`EFX.companionsMeet`) without referring to valuations. [Live.lean](EFX/Live.lean) applies it to the seven goods in Lemma 5(ii).

Fix an edge $u$ that cannot appear twice in a feasible list or in any feasible triple of disjoint edges. Let $D(u)$ consist of edges disjoint from $u$ that can be matched with it. For distinct $d,e$ in $D(u)$, any center of $(u,d)$ must lie on $d$. This allows the auxiliary list $(u,d,d)$. Augmenting $(u,e)$ from that list can add only $d$. Consequently $d$ and $e$ must intersect, or $(u,e,d)$ would be a feasible triple of disjoint edges.

## Verify the proof

The repository pins Lean 4.32.0 and Mathlib in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). With Elan, Git, Bash and Python 3 installed, run the following commands from the repository root.

```sh
lake exe cache get
bash verify.sh
```

The script checks that the single-file proof matches the modules, compiles it with trust level zero and audits the axiom dependencies. It replays the declarations with Lean's `leanchecker`. [CheckRoute.lean](CheckRoute.lean) confirms that the main theorem uses the new proof of Lemma 5(ii). The expected last line is `Lean kernel replay passed.` See the [replay log](verification/replay.txt).

## Check the statement independently

```sh
lake build EFX
lake env lean -t0 Audit.lean
lake env lean -t0 -R crosscheck -o .lake/build/lib/lean/SpecOnly.olean crosscheck/SpecOnly.lean
lake env lean -t0 -R crosscheck crosscheck/Confirm.lean
```

[SpecOnly.lean](crosscheck/SpecOnly.lean) first checks that the existence theorem is out of scope. It then proves an equivalent formulation that assigns each good a unique owner. A two-good test distinguishes EFX₀ from a condition that only checks positive marginal values.

[Confirm.lean](crosscheck/Confirm.lean) imports the proof, applies the equivalence, audits the 27 project modules and traces the main theorem to its key lemmas. The [recorded audit](crosscheck/run.txt) found only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.
