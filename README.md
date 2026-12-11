# LrcMathlib: Lean 4 Formalization for Sparse-Pair Dilation Spillover and the Chowla-Schur Dichotomy

Lean 4 (`leanprover/lean4:v4.36.0`) / Mathlib4 (`v4.36.0`) formalization accompanying **aiXiv:2612.03227**:
*Sparse-Pair Dilation Spillover in the Lonely Runner Conjecture and a Schur-Triple Dichotomy for Chowla's Cosine Problem* (Su MingKai).

## Contents (18 Lean 4 files)
- `LrcMathlib.lean`: root module (`distToInt`, `narrow_span_lonely_real`, `exp_spillover_identity`).
- `LrcMathlib/SparsePairTheorem.lean`: `sparse_pair_spillover_master`, `sparse_pair_baseline_beats_hujing`, `sparse_pair_loneliness_114`.
- `LrcMathlib/ChowlaCosine.lean`: `cosinePoly_coeff_zero`, `cosinePoly_sq_coeff_zero`, `chowla_schur_L2_L3_master`, `chowla_sum_free_sqrt_bound`, `chowla_sidon_sqrt_bound`, `chowla_general_schur_dichotomy`.
- `LrcMathlib/FourierFKG.lean`: `prod_coeff_zero_ge`, `pow_sum_dilate_coeff_zero_ge`, `dilate_pair_energy_ge_gcd_resonance`.
- `LrcMathlib/EndpointRieszBridge.lean`: `endpoint_self_safe`, `endpoint_weighted_witness`, `damped_riesz_nonneg`, `holder_L1_from_L2_L3`.
- Companion `LrcMathlib/` modules: `OriginExcisor`, `InductiveReduction`, `DilationSpillover`, `ContinuousSpillover`, `RationalCenters`, `LevelExcess`, `RationalBox`, `ToricMeasureBridge`, `ValuationConcentration`, `HuJingBridge`.
- `standalone_init/`: zero-dependency `Init` modules (`GeneralLowerBound`, `ExpSpillover`, `NarrowSpan`).

## Scope & Axioms
All 18 files contain zero `sorry`, zero `admit`, zero `native_decide`, and zero custom `axiom` declarations (standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- In `SparsePairTheorem.lean`, the Hu-Jing inequalities (2)-(4) are taken as explicit theorem hypotheses.
- In `ChowlaCosine.lean`, the first two moments of $F_A$ and the $L^2/L^3$ master cancellation are kernel-checked; the third-moment identity $\widehat{F_A^3}(0) = \frac{3}{4}T_3(A)$ and discrete grid orthogonality for $N > 3\max(A)$ enter `chowla_schur_L2_L3_master` as hypotheses.

## Reproduction
```bash
lake exe cache get
lake build LrcMathlib LrcMathlib.SparsePairTheorem LrcMathlib.ChowlaCosine LrcMathlib.FourierFKG LrcMathlib.EndpointRieszBridge
```
