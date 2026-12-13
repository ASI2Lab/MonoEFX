# 单调估值下的完整 EFX₀，至多多出四件物品

[英文论文 PDF（v9，10 页）](paper.pdf) · [English](README.md) · [Lean 单文件](standalone/EFXMonotone.lean) · [独立复核](crosscheck/README.md)

Guanyu Cui、Zihe Wang、Zhewei Wei 的论文 *The Exact Threshold for EFX with Monotone Valuations* 证明了任意 $n\ge 1$ 人、至多 $n+4$ 件物品、非负单调估值下完整 EFX₀ 分配的存在性。本仓库用 Lean 4 形式化了该主定理。

## 先看命题

[EFX/Spec.lean](EFX/Spec.lean) 只有命题定义。证明入口是 [EFX.lean](EFX.lean) 的 `EFX.monotone_four`。可直接在 [Audit.lean](Audit.lean) 中检查定理类型、公理和逐项写出的结论。

```lean
def Statement : Prop :=
  ∀ (n m : ℕ), 0 < n → m ≤ n + 4 →
  ∀ v : Fin n → Finset (Fin m) → ℝ,
  (∀ i S, 0 ≤ v i S) → (∀ i, Monotone (v i)) →
  ∃ X : Fin n → Finset (Fin m),
    (∀ g, ∃! i, g ∈ X i) ∧
    ∀ i j, ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i)
```

- `Fin n` 和 `Fin m` 分别给所有参与者和物品编号，允许没有物品和出现空包。`∃!` 同时保证每件物品分出且只分给一个人。
- `Monotone` 对应集合包含下的弱单调性。没有可加性、严格偏好、无并列或空包价值归零的假设。任意两人的估值可以不同。
- `g ∈ X j` 是对删物的唯一限制。即便删除不改变观察者的估值，也必须满足不等式。
- 更强的中间结论 `EFX.monotone_four_real` 只使用弱单调性。允许负实数也成立，因为推理只比较同一个人对不同集合的排序。

## 复验

使用 Lean 4.32.0 和 Mathlib 提交 `81a5d257c8e410db227a6665ed08f64fea08e997`。版本和传递依赖见 `lean-toolchain` 与 `lake-manifest.json`。源码包不含依赖或预编译证明。首次使用需要 Elan、Git、Bash 和 Python 3，并需要获取依赖或使用已有的匹配缓存。

在项目根目录运行以下命令。已备好对应版本的 Mathlib 时可以跳过第一条。

```sh
lake exe cache get
bash verify.sh
```

脚本先核对 [单文件版](standalone/EFXMonotone.lean) 与分模块源码和审计文件一致，再用 `lean -t0` 编译单文件，检查三项公理清单，并以 `leanchecker -v EFXMonotone` 由 Lean 内核重放本项目的声明。[依赖检查](CheckRoute.lean)还会确认主定理调用了引理 5(ii) 的新证明。成功时最后输出 `Lean kernel replay passed.`。单文件只导入 Mathlib，可以单独放到已有同版本 Mathlib 的项目中作为唯一源码检查。请勿把单文件和分模块版同时导入同一环境。

如需按文件阅读或修改，使用分模块方式。

```sh
lake build EFX
lake env lean -t0 Audit.lean
```

修改模块后用 `python3 flatten.py` 重新生成单文件，再运行 `bash verify.sh`。分模块证明含 26 个子模块和根文件，共 2,713 行。另有 17 行独立陈述检查及公理审计。

## 证明路线

| 阶段 | 关键声明 | 数学作用 |
|---|---|---|
| 弱偏好 | [Base](EFX/Base.lean) 中的 `reduce` | 按原值、件数、集合编号打破并列。原表上的严格违反在细化后仍会违反，因而可退回原表。 |
| 七件归约 | [Global](EFX/Global.lean)、[Two](EFX/Two.lean)、[Arena](EFX/Arena.lean) 中的 `board` | 从所有合法部分分配中选字典序最优者。若无完整解，排除仅有两位非单件持有者的情形。物品计数迫使三人各持两件，另剩一件，其余人各持一件。 |
| 辅助匹配 | [Fit](EFX/Fit.lean)、[Trade](EFX/Trade.lean)、[Pack](EFX/Pack.lean)、[Duel](EFX/Duel.lean) | 在辅助匹配中允许包重叠和重复，将实际分配的互不重叠条件保留在可实现的包组合中。 |
| 引理 5(ii) | [Intersection](EFX/Intersection.lean) 的 `companionsMeet` 和 [Live](EFX/Live.lean) 的 `Mate.live` | 在辅助匹配中重复一条边，用增广推出相交性质，再将它用于七件物品。 |
| 选边与共同首选 | [Favorite](EFX/Favorite.lean)、[Choose](EFX/Choose.lean)、[Marks](EFX/Marks.lean) | 证明最优清单有三条互异且两两相交的边，标记不能共用，并推出共同首选。 |
| 六点上的矛盾 | [Third](EFX/Third.lean)、[Triangle](EFX/Triangle.lean)、[Count](EFX/Count.lean)、[Finish](EFX/Finish.lean)、[Close](EFX/Close.lean) | 找到强制三角形。`Tri.one` 说明其中至多一条选中边，`Tri.finish` 证明这与标记和相交条件矛盾。`Board.absurdBoard` 关闭反证。 |

形式化直接处理所有 `m ≤ n + 4`，省去了论文中的虚拟物品和逐步扩大候选集的过程。全局最优化服务于存在性证明，无法由此推断查询次数。论文中带保底效用的七件引理也没有作为独立的加强定理导出。

## 已核验范围

分模块版在没有本项目旧编译产物的目录中逐个通过 `lean -t0`。另对单文件运行内核重放。主定理、公理审计所列的加强版和七件矛盾定理的依赖都只有 `propext`、`Classical.choice`、`Quot.sound`。源码中没有 `sorry`、`admit`、新公理声明或原生判定捷径。部分文件禁用了风格检查并提高了 tactic 的计算预算，这不影响内核类型检查。

核验对象为论文的主存在性定理。论文的多项式时间算法、确定性查询次数上下界和引用的多五件物品反例均不在此包的形式化范围内。此证明确认了相应范围内的次模及加性特例，任意件数的一般加性 EFX₀ 问题仍超出结论。

- [分模块编译记录](verification/modules.txt)
- [命题与公理输出](verification/audit.txt)
- [单文件重放记录](verification/replay.txt)
- [源码及核验记录的 SHA-256](SHA256SUMS.txt)
