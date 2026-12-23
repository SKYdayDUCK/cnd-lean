# cnd-lean

Lean 4 formalization of CND and ECND, two online server-selection algorithms for atomic congestion games with quantized hybrid feedback.

## Build

Install Lean through [elan](https://github.com/leanprover/elan). The repository pins Lean `v4.24.0` and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

```sh
git clone https://github.com/SKYdayDUCK/cnd-lean.git
cd cnd-lean
lake exe cache get
lake build
lake env lean Audit.lean
```

Use `import CNDLean` to bring the proofs into scope. `Audit.lean` checks that `CNDLean` can be imported alongside mathlib's optional-stopping module and reports the axioms of the theorem entry points below.

| Result | Lean declaration |
| --- | --- |
| CND, bounded model with explicit regret rates | `Part2.CNDHorizon.FiniteBounded.paper_original_main_with_rates` |
| CND, conditionally sub-Gaussian model with explicit regret rates | `Part2.CNDHorizon.FiniteSG.paper_original_sg_main_with_rates` |
| Adjacent-grid randomized rounding and the conditional moment bound | `Part2.AdjacentEncoderSG.conditional_mgf` |
| ECND, bounded model with unit confidence and radius scales | `Part2.ExponentialFiniteGap.unit_scale_budget_main` |
| ECND, conditionally sub-Gaussian model under the theorem's legality conditions | `Part2.ExponentialSGFinite.original_legal_budget_main` |

The source also includes probability transport, the conditionally negative definite radius, and the finite-horizon boundary cases. The theorem statements specify the feedback laws, confidence conditions, and rate assumptions.

## ECND with forecasts and an adjustment at expert entry

The current ECND rule uses earlier public load broadcasts in the convex selection problem. Probability transport assigns a surrogate cost to each expert. A separate term changes the weight of continuing experts relative to those entering in the next interval. With equal learning rates the common factor cancels until the active set changes.

The following declarations are in `Part2.JointECND`. Import `CNDLean` to use them.

| Result | Declarations | Source |
| --- | --- | --- |
| Transport cost and support span under an exact convex minimizer | `exact_geometry`, `price_bounds` | [Geometry](Lean/Part2/JointGeometry.lean), [bounds](Lean/Part2/JointBridge.lean) |
| Expert update, interval inequality, and covers | `Bank.segmentA3`, `Bank.bound` | [Interval analysis](Lean/Part2/JointProof.lean) |
| Bounded feedback and conditionally sub-Gaussian noise | `Theorem2_A4`, `E3`, `A4_SG`, `E3_SG` | [Probability bounds](Lean/Part2/JointProb.lean) |
| Explicit dynamic regret and dynamic pseudo-regret bounds | `A5`, `E4`, `SG.A5`, `SG.E4` | [Unit scales](Lean/Part2/JointUnit.lean), [sub-Gaussian case](Lean/Part2/JointSG.lean) |
| Common learning rate and entry of new experts | `A6`, `mass_before_entry`, `block_expert`, `block_total` | [Active weights](Lean/Part2/JointEntry.lean) |
| Constant-load example under the stated weight recurrence | `Counter.G1`, `Counter.pseudo_lower`, `Counter.realized_lower` | [Counterexample](Lean/Part2/JointCounter.lean) |
| Action correction in the expert update | `Q4_joint`, `Q5_joint`, `corrected_stop` | [Path bounds](Lean/Part2/JointProb.lean), [stopping rule](Lean/Part2/JointAudit.lean) |

The probability bounds take the sampling model, measurability, and the stated weight and coverage conditions as inputs. A4 and E3 retain the error in excess of the chosen radii. The explicit rates require additional assumptions on priors, learning rates, and interval covers. The entry bound uses the active-weight inequality. The counterexample starts from an aggregate recurrence and assumes the corresponding sampling probabilities for its realized-regret conclusion.

The current proofs leave open the construction of a single execution satisfying all interfaces, the full interval enumeration behind the counterexample, the rounding and counting arguments for a concrete block schedule, and verification of the floating-point implementation. The sections below also document results for the earlier ECND update.

## Explicit dynamic regret rates for the original ECND update

The bounded and conditionally sub-Gaussian cases are covered by
`Part2.ExponentialSublinear.bounded_dynamic_regret` and
`Part2.ExponentialSublinear.sg_dynamic_regret`. Both use the original
exponential update, a uniform expert prior, unit confidence and radius
scales, and a fixed rate in the following band for each expert.

$$
\frac{1}{4W\sqrt T} \le \eta_e \le \frac{1}{2W\sqrt T}.
$$

Here $T$ is the horizon and $W$ is the broadcast-cost span bound.
If each constant-arm interval needs at most $q_T$ cover pieces, each
served by an expert starting at that piece, the expert term is at most
$4W(s+1)q_T\sqrt T(\log |E| + e - 2)$, where $s$ is the comparator
switch count and $|E|$ is the expert count. The sampling term scales as
$\sqrt{T(s+1)}$ up to logarithms, and the private-learning budget enters
once. The bounds hold simultaneously for all comparator paths at the
chosen horizon on one high-probability event.

`all_interval_schedule` constructs a bank of $KT(T+1)$ virtual experts,
including inactive endpoint pairs, with one piece per comparison run.
For fixed server count and cost scales, $(s+1)\log T=o(\sqrt T)$ suffices
for sublinear regret with this bank. The asymptotic implication is checked
in `Part2.ExponentialSublinearLimit`. The library also checks a linear
regret example for a fixed positive rate in the expert update.

## Dynamic pseudo-regret and tracking lower bounds

The bounded and conditionally sub-Gaussian theorems use weighted candidate costs on each realized history. All paths are controlled simultaneously. The CND bounds use a single full-horizon information budget. The lower bound fixes the cost sequence independently of the learner's random seed.

| Result | Lean declaration |
| --- | --- |
| CND interval and path bounds | `Part2.CNDHorizon.PseudoBounded.joint`, `Part2.CNDHorizon.PseudoBounded.dynamic` |
| Explicit bound for every switch budget | `Part2.CNDHorizon.PseudoBounded.budget_upper` |
| Sub-Gaussian extension | `Part2.CNDHorizon.PseudoSG.dynamic` |
| ECND with actual pairwise shortfall | `Part2.PseudoExp.bounded_K1a`, `Part2.PseudoExp.bounded_K1a_zero` |
| ECND under the stated schedule | `Part2.PseudoExp.bounded_K2`, `Part2.PseudoExpSG.dynamic` |
| Probability and expectation lower bounds, K ≥ 2 | `Part2.TrackingLower.is_maximum`, `Part2.TrackingLower.maximum_lower_bound` |
| Pure exponential update on alternating blocks | `Part2.ExponentialBlocks.pseudo_M1`, `Part2.ExponentialBlocks.realized_M1` |
| Separate second-order exponential rule | `Part2.CNDHorizon.CorrectedPseudo.paper_depth_joint` |
| Uniform rounding, two broadcast codes, per-request aggregation | `Part2.PaperBridge.unbiased`, `decode`, `per_request` |

The probability and expectation witnesses may be different. The lower bound identifies the dependence on time and switch budget with other parameters fixed. The experiment code uses the original exponential rule. The modified recursive rule and its feedback laws are in the Corrected modules.

## Appendix Q — Action correction in the expert update

[QCoordination.lean](Lean/Part2/QCoordination.lean) studies how the correction affects the next round's choices at a fixed history. It includes the finite optimal strength result and the response identity.

[QRegret.lean](Lean/Part2/QRegret.lean) gives the dynamic pseudo-regret and realized dynamic regret bounds in `Part2.QRegret.Q4_physical` and `Part2.QRegret.Q5_physical`. These theorems take the transport inequality, interval bound for the experts, and action tail bound as hypotheses. The one-step result `conditional_law` treats a fixed law. The concentration result `Q2` assumes the corresponding conditional moment bound for the process.

The [supplement notes](README-Q.txt) map the paper to the Lean files. Compare the output of `lake env lean Audit.lean` with the [recorded axiom report](verification/axioms.txt) for 138 declarations, including 75 from Appendix Q.

## License

The formalization is released under the [MIT License](LICENSE). Its [mathlib dependency](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/LICENSE) is licensed under Apache 2.0.

## 中文说明

本仓库包含 CND 和 ECND 的 Lean 4 证明，覆盖有界潜在对抗性漂移、条件次高斯扩展，以及指数专家更新的遗憾界。运行上面的命令即可构建并查看主要定理依赖的公理。

本次扩展包括 CND 与 ECND 的动态伪遗憾、公共负载跟踪下界、纯指数更新的交替块反例，以及二阶修正更新的独立递归证明。各入口和适用条件见上表与相应定理类型。

附录 Q 研究在专家更新中引入动作校正后，用户下一轮的选择如何变化，并在相应假设下给出动态伪遗憾界和动态遗憾界。两个定理的入口分别为 `Part2.QRegret.Q4_physical` 和 `Part2.QRegret.Q5_physical`。可用上面的审计命令核对[公理依赖记录](verification/axioms.txt)。

### 使用历史广播和新旧区间专家权重调整的 ECND

新增证明位于 `Part2.JointECND` 命名空间。终端利用历轮公共负载广播校正选择概率，通过概率传输计算专家代价，再根据校正前后的平均代理代价差调整新旧专家的相对权重。各层学习率相同时，当前活跃专家的权重占比保持不变，新专家加入时的权重占比会随之改变。

有界模型下的区间界和动态伪遗憾界分别见 `Theorem2_A4` 和 `E3`。满足额外的先验、学习率和区间覆盖条件时，显式界见 `A5`、`E4` 及条件次高斯扩展 `SG.A5`、`SG.E4`。式（A6）描述了新专家加入时的权重占比对区间界的影响。附录 Q 的动作校正结论见 `Q4_joint` 和 `Q5_joint`。

上述证明以各定理列明的采样律、更新关系和覆盖条件为前提。尚需补齐完整在线轨迹与这些前提的对应、反例从所有区间到聚合递推的推导、具体分块方案的取整与计数，以及浮点实现的验证。
