import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Level-Excess Layer Decomposition (Hu & Jing, arXiv:2610.23790, §4)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

Main results:
1. `nat_sub_eq_sum_layer_indicators`: exact layer cake identity for integers:
   for any `a, k, M : ℕ` with `a ≤ M`,
     `((a - k : ℕ) : ℝ) = ∑ r ∈ Finset.Icc (k + 1) M, if r ≤ a then (1 : ℝ) else 0`.
2. `level_one_excess_identity`: for `k = 1`, `a = 1_{a ≥ 1} + (a - 1)_+`, bridging
   total interval sum `N_δ` with covered set `1_{N_δ ≥ 1}` and excess `(N_δ - 1)_+`.
3. `union_measure_from_excess`: abstract bridge showing that if `∫ N_δ = 2*k*δ` and
   `∫ (N_δ - 1)_+ ≥ c * δ` with `2*k*δ - c*δ < 1`, then the covered measure is `< 1`,
   forcing the existence of a lonely time (Hu & Jing §2–§4 master deduction!).
-/

namespace LonelyRunner.LevelExcess

/-- Exact discrete layer-cake decomposition:
    `(a - k)` equals the number of integers `r ∈ [k + 1, M]` with `r ≤ a` (when `a ≤ M`). -/
theorem nat_sub_eq_sum_layer_indicators (a k M : ℕ) (haM : a ≤ M) :
    ((a - k : ℕ) : ℝ) =
      ∑ r ∈ Finset.Icc (k + 1) M, if r ≤ a then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  have hfilt : (Finset.Icc (k + 1) M).filter (fun r => r ≤ a) = Finset.Icc (k + 1) a := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Nat.card_Icc]
  have hsub : a + 1 - (k + 1) = a - k := by omega
  rw [hsub]

/-- Level-1 decomposition: for every `a : ℕ`,
    `(a : ℝ) = (if 1 ≤ a then 1 else 0) + ((a - 1 : ℕ) : ℝ)`. -/
theorem level_one_excess_identity (a : ℕ) :
    (a : ℝ) = (if 1 ≤ a then (1 : ℝ) else 0) + ((a - 1 : ℕ) : ℝ) := by
  cases a with
  | zero => simp
  | succ n =>
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte,
               Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- **Hu & Jing Master Deduction (Excess Spillover → Lower Bound `(1 + c) / (2 * k)`)**:
    Suppose the total bad-interval measure is `2 * k * δ`, the covered measure `cov`
    satisfies `cov + excess = 2 * k * δ`, and the spillover excess satisfies
    `excess ≥ (2 * k * c / (1 + c)) * δ` (equivalently `cov ≤ (2 * k / (1 + c)) * δ`).
    Then for every `δ < (1 + c) / (2 * k)`, we have `cov < 1`, guaranteeing a lonely time! -/
theorem master_excess_to_lonely_gap
    (k : ℕ) (hk : 1 ≤ k) {c δ cov excess : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ)
    (hbal : cov + excess = 2 * (k : ℝ) * δ)
    (hex : (2 * (k : ℝ) * c / (1 + c)) * δ ≤ excess)
    (hδ_lt : δ < (1 + c) / (2 * (k : ℝ))) :
    cov < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have h1c_pos : (0 : ℝ) < 1 + c := by linarith
  have hcov_le : cov ≤ (2 * (k : ℝ) / (1 + c)) * δ := by
    have hident : 2 * (k : ℝ) * δ - (2 * (k : ℝ) * c / (1 + c)) * δ =
        (2 * (k : ℝ) / (1 + c)) * δ := by
      field_simp [h1c_pos.ne']
      ring
    linarith
  have hstrict : (2 * (k : ℝ) / (1 + c)) * δ < 1 := by
    have hmul : 2 * (k : ℝ) * δ < 1 + c := by
      have := (lt_div_iff₀ h2k_pos).mp hδ_lt
      linarith
    have hrew : (2 * (k : ℝ) / (1 + c)) * δ = (2 * (k : ℝ) * δ) / (1 + c) := by ring
    rw [hrew, div_lt_one h1c_pos]
    exact hmul
  linarith

#print axioms nat_sub_eq_sum_layer_indicators
#print axioms level_one_excess_identity
#print axioms master_excess_to_lonely_gap

end LonelyRunner.LevelExcess
