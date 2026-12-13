# 单调估值下的完整 EFX₀，至多多出四件物品

[英文论文 PDF（v10，10 页）](paper.pdf) · [English](README.md) · [Lean 单文件](standalone/EFXMonotone.lean) · [独立复核](crosscheck/README.md)

Guanyu Cui、Zihe Wang、Zhewei Wei 的论文 *The Exact Threshold for EFX with Monotone Valuations* 证明了任意 $n\ge 1$ 人、至多 $n+4$ 件物品、非负单调估值下完整 EFX₀ 分配的存在性。本仓库用 Lean 4 形式化了定理 1、引理 3 的两种结局，以及第二种结局中分出最后一件物品的步骤。

## 定理 1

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

## 引理 3 与最后一次加物

[引理 3 的直接陈述](EFX/SevenPaper.lean#L79)使用论文中的参与者与物品。集合 $O$ 有七件物品，三名核心参与者各持其中两件，三对互不相交。其他人各持一件不同的外部物品，所有外部物品都已分出。每个人对自己初始包的估值都至少等于自己在 $O$ 中最喜欢的单件的价值。

[七件引理](EFX/Seven.lean#L156)保证存在满足 EFX₀ 的分配。所有人都拿到非空包，所有外部物品仍然单放，允许换主人。每人仍满足上面的单件价值下界，每名原先持有外部单件的参与者还保住该单件的价值。此时有两种可能。

1. 所有物品都已分出。
2. $O$ 中恰有三对和唯一一件余物，且有一个无人嫉妒的外部单件包。

在第二种结局中，[把余物交给无人嫉妒的外部单件包的持有人](EFX/Seven.lean#L200)。删去余物，留下的原单件无人嫉妒。删去原单件，留下的是余物。它属于 $O$，因此每个人都至少同样看重自己的包。相对加物前，每个人的效用都不降，因此[最终完整分配](EFX/Seven.lean#L249)仍然保持两类下界。此前重新分配时，三名核心参与者的效用可以低于原二件包的价值。

[从论文假设导出匹配表示](EFX/SevenPaper.lean#L8)与[打破并列时保留下界](EFX/Seven.lean#L104)均已形式化。引理 3 与定理 1 共用组合论证，前者不依赖后者。

## 复验

使用 Lean 4.32.0 和 Mathlib 提交 `81a5d257c8e410db227a6665ed08f64fea08e997`。版本和传递依赖见 `lean-toolchain` 与 `lake-manifest.json`。源码包不含依赖或预编译证明。首次使用需要 Elan、Git、Bash 和 Python 3.9 或更高版本，并需要获取依赖或使用已有的匹配缓存。

在项目根目录运行以下命令。已备好对应版本的 Mathlib 时可以跳过第一条。

```sh
lake exe cache get
bash verify.sh
```

脚本先核对[单文件版](standalone/EFXMonotone.lean)与分模块源码和审计文件一致，再用 `lean -t0` 编译单文件，核对七项声明的公理依赖，并用 Lean 自带的 `leanchecker` 重放项目声明。[依赖检查](CheckRoute.lean)分别追踪定理 1、引理 3 及最后加物的证明。成功时最后输出 `Lean kernel replay and dependency checks passed.`。也可以用 `bash verify.sh --packages /absolute/path/to/.lake/packages` 指定已编译的依赖缓存，脚本会先核对各依赖的提交版本。

要从空的输出目录逐个编译 29 个证明模块及 `Audit.lean`，运行以下命令。

```sh
lake env python3 check_modules.py
```

如需按文件阅读或修改，使用分模块方式。

```sh
lake build EFX
lake env lean -t0 -DwarningAsError=true Audit.lean
```

修改模块后用 `python3 flatten.py` 重新生成单文件，再运行 `bash verify.sh`。单文件只导入 Mathlib。请勿把单文件和分模块版同时导入同一环境。

## 证明路线

| 阶段 | 关键声明 | 数学作用 |
|---|---|---|
| 弱偏好 | [Base](EFX/Base.lean) 中的 `reduce` | 按原值、件数、集合编号打破并列。原表上的严格违反在细化后仍会违反，因而可退回原表。 |
| 七件归约 | [Global](EFX/Global.lean)、[Two](EFX/Two.lean)、[Arena](EFX/Arena.lean) 中的 `board` | 从所有合法部分分配中选字典序最优者。若无完整解，排除仅有两位非单件持有者的情形。物品计数迫使三人各持两件，另剩一件，其余人各持一件。 |
| 辅助匹配 | [Fit](EFX/Fit.lean)、[Trade](EFX/Trade.lean)、[Pack](EFX/Pack.lean)、[Duel](EFX/Duel.lean) | 在辅助匹配中允许包重叠和重复，将实际分配的互不重叠条件保留在可实现的包组合中。 |
| 引理 5(ii) | [Intersection](EFX/Intersection.lean) 的 `companionsMeet` 和 [Live](EFX/Live.lean) 的 `Mate.live` | 在辅助匹配中重复一条边，用增广推出相交性质，再将它用于七件物品。 |
| 选边与共同首选 | [Favorite](EFX/Favorite.lean)、[Choose](EFX/Choose.lean)、[Marks](EFX/Marks.lean) | 证明最优清单有三条互异且两两相交的边，标记不能共用，并推出共同首选。 |
| 六点上的矛盾 | [Third](EFX/Third.lean)、[Triangle](EFX/Triangle.lean)、[Count](EFX/Count.lean)、[Finish](EFX/Finish.lean)、[Close](EFX/Close.lean) | 找到强制三角形。`Tri.one` 说明其中至多一条选中边，`Tri.finish` 证明这与标记和相交条件矛盾。`Board.absurdBoard` 关闭反证。 |

形式化直接处理所有 `m ≤ n + 4`，省去了论文中的虚拟物品和逐步扩大候选集的过程。全局最优化服务于存在性证明，无法由此推断查询次数。七件引理单独导出为 `EFX.Seven.lemma_three`。

## 已核验范围

分模块版在没有本项目旧编译产物的目录中逐个通过 `lean -t0`。另对单文件运行内核重放。复核覆盖项目内的全部声明，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`。源码中没有 `sorry`、`admit`、新公理声明或原生判定捷径。部分文件禁用了风格检查并提高了 tactic 的计算预算，这不影响内核类型检查。

论文的算法运行时间、第 7 节的确定性查询次数上下界、引用文献中的反例和依赖这些反例的完整阈值推论都在本次核验范围之外。此证明确认了相应范围内的次模及加性特例，任意件数的一般加性 EFX₀ 问题仍超出结论。

- [分模块编译记录](verification/modules.txt)
- [命题与公理输出](verification/audit.txt)
- [单文件重放记录](verification/replay.txt)
- [源码及核验记录的 SHA-256](SHA256SUMS.txt)
