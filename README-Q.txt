Dynamic Server Selection for Mobile Edge Computing with Low-Bit Hybrid Feedback
Tianyu Wang, Xiuguo Zhang, Gengyu Fu and Zhiying Cao

This supplement contains the Lean sources for the paper and Appendix Q.
Unzip this archive and run the following commands in its root directory
with elan and Git available. No clone of the earlier release is needed.

lake exe cache get
lake build
lake env lean Audit.lean

The snapshot extends cnd-lean commit 6d5bef03 using Lean 4.24.0.
Lean/Part2/QCoordination.lean covers the one-step results, strength limits,
optimal correction and responses for a finite law with the history fixed.
Lean/Part2/QRegret.lean covers the action correction, interval tails,
expert updates, path bounds and rate calculations. Q4_physical and
Q5_physical use the M1 model and take the transport inequality, expert
envelope and action tail as hypotheses. See Q1, envelope, action_failure
and Q2 for the corresponding steps. conditional_law proves the one-step
MGF inequality for a fixed law. The conditional MGF for the process is an
explicit input to Q2. dyadic and depth_rate give the second-order bound.
Audit.lean checks 138 public statements, including 75 in Appendix Q.
verification/axioms.txt contains the audit output.
Astra 6.3 assisted the preparation and checking of the Lean proofs.
