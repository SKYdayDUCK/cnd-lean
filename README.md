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

## Explicit dynamic regret rates for ECND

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
