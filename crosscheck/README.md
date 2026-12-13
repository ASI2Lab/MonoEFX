# EFX₀ 主存在性定理复核

原复核对照了[英文论文 v7](https://github.com/ASI2Lab/MonoEFX/blob/448386cdbedc116ca915a0d6c3a9fed35f84666b/paper.pdf) 的定理 1、公式 (1) 和 Lean 中的 `EFX.monotone_four`。[英文论文 v10](../paper.pdf) 中这两处的 LaTeX 源码与 v7 逐字相同。这两个复核文件独立于主证明，使用相同的 Lean 4.32.0 和锁定版本的 Mathlib。

## 数学陈述

论文允许任意正人数 n、0 到 n + 4 件物品，以及任意逐人非负、对集合包含弱单调的实值估值。可以有并列和空包。原 Lean 陈述用 `∀ g, ∃! i, g ∈ X i` 表达完整分配，对每个实际属于目标包的物品调用 `erase`。

[SpecOnly.lean](SpecOnly.lean) 只从项目导入 `EFX.Spec`，并检查主定理不在环境中。它用函数 `owner` 给每件物品指定唯一主人。对每个观察者 i 和每件物品 g，比较 i 自己的物品与所有满足下式的物品 x 组成的集合。

```lean
owner x = owner g ∧ x ≠ g
```

该定义直接重建删物后的余包，无须筛去任何零边际物品。`allocation_iff` 对每张估值表证明两种存在性条件双向等价，甚至不需要估值单调性和件数上界。`statement_iff` 进一步核对整条定理的量词和假设。读者可以直接对照 `paper` 和论文原文，纸面自然语言与符号定义之间的对应仍由人判断。

## 一项会区分不同定义的测试

两个人对两件物品都分别估值 1 和 0，估值可加。把两件都给第一个人。只删除正价值或正边际价值的物品时，余包价值为 0，会通过。去掉零价值的那件时，第二个人拿着空包，却看到余包价值为 1，违反 0 ≥ 1。附加文件证明该估值满足假设，同时证明这一分配通过两个较弱的检验而未通过 EFX₀。这一例子只针对特定分配。

## 证明依赖

[Confirm.lean](Confirm.lean) 在等价性证明之后导入原主定理，推出用主人函数表述的结论。它还遍历 EFX 各模块的声明，拒绝新增公理或三个标准公理之外的依赖，并追踪定理 1、引理 3 与最后加物步骤的证明依赖。[日志](run.txt)确认依赖经过 `EFX.companionsMeet` 和 `EFX.Board.Mate.live`。复核同时检查引理 3 没有调用主存在性定理。日志中的 29 个模块包括 28 个子模块和 `EFX.lean`，声明数包括 Lean 自动生成的辅助声明。

## 复验方式

在仓库根目录运行下列命令。

```sh
lake build EFX
lake env lean -t0 -DwarningAsError=true Audit.lean
lake env lean -t0 -DwarningAsError=true -R crosscheck -o .lake/build/lib/lean/SpecOnly.olean crosscheck/SpecOnly.lean
lake env lean -t0 -DwarningAsError=true -R crosscheck crosscheck/Confirm.lean
```

## 范围

主人函数与逐包定义的等价性检查针对定理 1。[引理 3](../EFX/SevenPaper.lean#L79)直接用参与者与物品给出两种结局，[最后加物](../EFX/Seven.lean#L200)另有证明。两项都纳入模块公理与依赖审计。论文的算法运行时间、查询复杂度及引用文献中的反例均未形式化。单文件的[内核重放](../verification/replay.txt)使用 Lean 自带的 `leanchecker`，与编译步骤共享 Lean 内核。
