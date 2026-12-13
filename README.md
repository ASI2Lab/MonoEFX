# MonoEFX

**The Exact Threshold for EFX with Monotone Valuations**

Guanyu Cui, Zihe Wang, and Zhewei Wei · [Paper (v11, 10 pages)](paper.pdf) · [中文说明](README.zh-CN.md)

This repository gives Lean 4 proofs of the main existence theorem and the seven-good lemma. The latter includes both outcomes of Lemma 3 and the final step that assigns the spare.

| Paper | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 | `EFX.monotone_four` | [Statement](EFX/Spec.lean) and [proof](EFX.lean) |
| Lemma 3, stated in terms of agents and goods | `EFX.Seven.lemma_three` | [SevenPaper.lean](EFX/SevenPaper.lean#L79) |
| Lemma 3, using the multiset representation | `EFX.Seven.seven_goods` | [Seven.lean](EFX/Seven.lean#L156) |
| Assigning the spare in case (ii) | `EFX.Seven.finish_second` | [Seven.lean](EFX/Seven.lean#L200) |
| Complete EFX with both value guarantees | `EFX.Seven.seven_complete` | [Seven.lean](EFX/Seven.lean#L249) |

[Single-file proof](standalone/EFXMonotone.lean) · [Kernel replay](verification/replay.txt) · [Cross-checks](crosscheck/README.md)

## Theorem 1

For every $n \ge 1$ and $0 \le m \le n + 4$, any $n$ agents with nonnegative monotone valuations on $m$ indivisible goods admit a complete EFX₀ allocation. Every good belongs to exactly one agent. Bundles may be empty. For every observer $i$, agent $j$ and good $g \in X_j$,

$$
v_i(X_i) \ge v_i(X_j \setminus \{g\}).
$$

The inequality applies even when removing $g$ leaves observer $i$'s value for $X_j$ unchanged. Ties are allowed, and valuations need not be additive.

## Lemma 3

Let $O$ consist of seven goods. Three core agents hold pairwise disjoint pairs from $O$, one pair each. Each remaining agent holds a distinct singleton outside $O$, and every outside good is assigned. Each agent values her own bundle at least as much as any one good in $O$.

The lemma gives an EFX allocation with all bundles nonempty and all outside goods still in singleton bundles. Each agent keeps the lower bound from $O$. Each original outside agent also gets at least the value of her initial singleton, even if it changes hands. One of two outcomes holds.

1. All goods are assigned.
2. Three pairs cover six goods in $O$, exactly one good is unassigned, and at least one outside singleton is unenvied.

In the second case, give the spare to the holder of that singleton. Removing the spare leaves the unenvied singleton. Removing the original good leaves the spare, which is covered by everyone's lower bound. This last step weakly improves every agent's value. The preceding rearrangement may reduce what the three core agents receive relative to their initial pairs.

[SevenPaper.lean](EFX/SevenPaper.lean) derives the matching representation from the original hypotheses. [Seven.lean](EFX/Seven.lean#L104) preserves the initial bounds when breaking ties. Theorem 1 and Lemma 3 share the combinatorial contradiction in [Close.lean](EFX/Close.lean). The proof of Lemma 3 does not invoke Theorem 1.

## Lemma 5(ii)

[Intersection.lean](EFX/Intersection.lean) proves the intersection property (`EFX.companionsMeet`) without referring to valuations. [Live.lean](EFX/Live.lean) applies it to the seven goods in Lemma 5(ii).

Fix an edge $u$ that cannot appear twice in a feasible list or in any feasible triple of disjoint edges. Let $D(u)$ consist of edges disjoint from $u$ that can be matched with it. For distinct $d,e$ in $D(u)$, any center of $(u,d)$ must lie on $d$. This allows the auxiliary list $(u,d,d)$. Augmenting $(u,e)$ from that list can add only $d$. Consequently $d$ and $e$ must intersect, or $(u,e,d)$ would be a feasible triple of disjoint edges.

## Verify the proofs

The project pins [Lean 4.32.0](lean-toolchain) and [Mathlib and its dependencies](lake-manifest.json). With Elan, Git, Bash and Python 3.9 or later, run these commands from the repository root.

```sh
lake exe cache get
bash verify.sh
lake env python3 check_modules.py
```

The first command obtains the dependency cache. To reuse already built dependencies from another Lake project, run `bash verify.sh --packages /absolute/path/to/.lake/packages`. The script checks the pinned revisions before using that cache.

[verify.sh](verify.sh) checks that the single-file proof matches the modules, compiles it at trust level zero, checks the axiom lists, and replays the project declarations with Lean's `leanchecker`. [CheckRoute.lean](CheckRoute.lean) audits all project declarations and traces the dependencies of the main theorem, the seven-good lemma and the completion step. The expected last line is `Lean kernel replay and dependency checks passed.`

[check_modules.py](check_modules.py) separately compiles the 29 proof modules and [Audit.lean](Audit.lean) in a fresh directory. See the [module build](verification/modules.txt) and [statements and axiom lists](verification/audit.txt). After editing the modules, regenerate the single file with `python3 flatten.py`.

## Check the statement independently

```sh
lake build EFX
lake env lean -t0 -DwarningAsError=true Audit.lean
lake env lean -t0 -DwarningAsError=true -R crosscheck -o .lake/build/lib/lean/SpecOnly.olean crosscheck/SpecOnly.lean
lake env lean -t0 -DwarningAsError=true -R crosscheck crosscheck/Confirm.lean
```

[SpecOnly.lean](crosscheck/SpecOnly.lean) proves an equivalent formulation of Theorem 1 using a unique owner for every good, before importing the existence proof. A two-good test distinguishes EFX₀ from a condition that checks only positive marginal values. [Confirm.lean](crosscheck/Confirm.lean) imports the proof, applies the equivalence and audits the project modules. The [recorded audit](crosscheck/run.txt) found only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

## Scope

The global formal proof uses an optimal partial allocation and does not follow every step of the paper's algorithm. The running time, the query bounds in Section 7, the cited counterexamples and the threshold corollary that uses those counterexamples are outside this verification. Kernel replay uses Lean's own kernel.
