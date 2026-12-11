# 外平面多重图强边色数的 Lean 形式化

对应英文论文《The strong chromatic index of outerplanar multigraphs》。使用 Lean 4.33.1 和同版本 Mathlib。

| 论文位置 | Lean 声明 |
| --- | --- |
| 定理 1 的完整极值公式 | `OuterplanarStrong.exact_extremal_value` |
| \(D\ge 3\) 的一般上界 | `OuterplanarStrong.upper_ge_three` |
| \(D=0,1,2\) 的上界 | `OuterplanarStrong.upper_zero`、`upper_one`、`upper_two` |
| 六顶点锐例的度数和二部性 | `Extremal.graph6_degree_exact`、`Extremal.graph6_bipartite` |
| 每个 \(D\ge 5\) 对原候选式的反例 | `Extremal.counterexample_to_old_bound` |
| 至多五个顶点时原候选式给出上界 | `OuterplanarStrong.old_bound_holds_on_five_vertices` |
| 第 3 节的带叶圈归纳及其多重图桥接 | `CycleModel.colorable`、`Multigraph.strongColoring_of_cycleLeafChart` |
| 第 4 节的分隔、拼接与拆点 | `SeparatorColoring.lean`、`EarSplit.lean`、`ReductionDriver.lean` |

顶点类型和标号边副本类型分别参数化。顶点度数是关联副本的数量。`Multigraph.strongChromaticIndex` 取可用的最小调色板大小，`Index.lean` 证明它与着色存在性等价。极值定理同时证明统一上界和达到上界的实例。

外平面性采用圆周次序与不交叉弦的表示。`SupportGeometry.lean` 证明，有限支撑图的这一表示与顶点位于抛物线上的无交叉直线画法等价。圆周图表和几何桥接源自 Li–Li–Liu 打包边染色形式化。所需实现已纳入本项目。

## 核验

在本目录运行 `.\Verify.ps1`。如果已有同版本的 Mathlib 编译缓存，可离线使用 `.\Verify.ps1 -PackageCache <packages目录>`。[Audit.lean](Audit.lean) 核对主定理类型，并检查关键声明的公理依赖。审计只允许 `propext`、`Classical.choice` 和 `Quot.sound`。
