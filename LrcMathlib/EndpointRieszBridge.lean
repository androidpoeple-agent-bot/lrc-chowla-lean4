import LrcMathlib
import LrcMathlib.InductiveReduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Dual Endpoint Measure, Damped Riesz Weight & L²/L³ Excess Bridge (`EndpointRieszBridge.lean`)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

Upgrades our two self-invented general-`k` tools into formal Mathlib4 theorems:

1. `endpoint_self_safe`: for ANY `v_j ≥ 1`, ANY `δ ∈ (0, 1/2]` (including the full LRC target
   `δ = 1 / (k + 1)`), and EVERY `m : ℕ`, the right-endpoint time `t_m = (m + δ) / v_j`
   automatically satisfies `distToInt (t_m * v_j) = δ` (eliminating runner `j` unconditionally).
2. `endpoint_weighted_witness` (**General-`k` Zero-Measure-Bypassing Witness Principle**):
   for ANY finite speed set `V`, ANY `v_j ∈ V` (`v_j > 0`), ANY `δ ∈ (0, 1/2]`, and ANY
   non-negative weight `W : ℝ → ℝ` on the discrete endpoint set `E_j^+(δ) = {(m+δ)/v_j | m < v_j}`,
   if
     `∑ m ∈ range v_j, W (t_m) * badCount(V.erase v_j, δ, t_m) < ∑ m ∈ range v_j, W (t_m)`,
   then `∃ m < v_j` such that `t_m = (m + δ) / v_j` witnesses `distToInt (t_m * v) ≥ δ`
   for ALL `v ∈ V` — directly bypassing the continuous zero-measure needle wall on tight sets!
3. `damped_riesz_nonneg`: for ANY finite set `S : Finset ℕ` and damping `|α| ≤ 1`,
   the damped Riesz product `∏ v ∈ S, (1 - α * Real.cos (2 * Real.pi * v * t))` is
   unconditionally non-negative for all `t : ℝ`.
4. `holder_L1_from_L2_L3` (**General-`k` `L²/L³` Excess Dichotomy**):
   for ANY finite weighted nonnegative family `(w_i, x_i)`,
     `(∑ i ∈ s, w_i * x_i^2)^2 ≤ (∑ i ∈ s, w_i * x_i) * (∑ i ∈ s, w_i * x_i^3)`,
   bridging `FourierFKG` + `OriginExcisor` `L²` variance directly to `L¹` excess.
-/

namespace LonelyRunner.EndpointRieszBridge

open LonelyRunner LonelyRunner.InductiveReduction

/-- The `m`-th right-endpoint time of runner `vj` at threshold `δ`: `t_m = (m + δ) / vj`. -/
noncomputable def endpointTime (vj : ℕ) (δ : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) + δ) / (vj : ℝ)

/-- **Self-Guarantee on the Endpoint Set `E_j^+(δ)`**:
    At every endpoint time `t_m = (m + δ) / vj` (`vj > 0`, `0 ≤ δ ≤ 1/2`),
    runner `vj` itself attains `distToInt (t_m * vj) = δ`. -/
theorem endpoint_self_safe {vj : ℕ} (hvj : 0 < vj) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (m : ℕ) :
    distToInt (endpointTime vj δ m * (vj : ℝ)) = δ := by
  unfold endpointTime
  have hvjR : (vj : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hvj.ne'
  have hmul : (((m : ℝ) + δ) / (vj : ℝ)) * (vj : ℝ) = δ + ((m : ℤ) : ℝ) := by
    push_cast
    field_simp [hvjR]
    ring
  rw [hmul, distToInt_add_int]
  unfold distToInt
  have hfr : Int.fract δ = δ := Int.fract_eq_self.mpr ⟨hδ0, by linarith⟩
  rw [hfr]
  exact min_eq_left (by linarith)

/-- Count of runners in `U` that are strictly inside the bad zone `distToInt (t * v) < δ`. -/
noncomputable def badCount (U : Finset ℕ) (δ t : ℝ) : ℕ :=
  (U.filter (fun v : ℕ => distToInt (t * (v : ℝ)) < δ)).card

/-- **General-`k` Weighted Endpoint Witness Principle**:
    If a non-negative weight `W` on `E_j^+(δ)` makes the weighted sum of `badCount` on
    `V.erase vj` strictly smaller than the total weight `∑ W`, then SOME endpoint
    `t_m = (m + δ) / vj` (`m < vj`) is a valid lonely witness for ALL `v ∈ V` at threshold `δ`! -/
theorem endpoint_weighted_witness (V : Finset ℕ) {vj : ℕ} (hvj : 0 < vj)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (W : ℝ → ℝ) (hW_nn : ∀ m ∈ Finset.range vj, 0 ≤ W (endpointTime vj δ m))
    (hstrict :
      ∑ m ∈ Finset.range vj,
          W (endpointTime vj δ m) * (badCount (V.erase vj) δ (endpointTime vj δ m) : ℝ) <
        ∑ m ∈ Finset.range vj, W (endpointTime vj δ m)) :
    ∃ m ∈ Finset.range vj,
      ∀ v ∈ V, δ ≤ distToInt (endpointTime vj δ m * (v : ℝ)) := by
  by_contra h
  push Not at h
  have hge : ∀ m ∈ Finset.range vj,
      W (endpointTime vj δ m) ≤
        W (endpointTime vj δ m) * (badCount (V.erase vj) δ (endpointTime vj δ m) : ℝ) := by
    intro m hm
    obtain ⟨v, hvV, hvbad⟩ := h m hm
    have hv_ne : v ≠ vj := by
      intro heq
      subst heq
      have hself := endpoint_self_safe hvj hδ0 hδhalf m
      linarith
    have hv_in :
        v ∈ (V.erase vj).filter (fun u : ℕ => distToInt (endpointTime vj δ m * (u : ℝ)) < δ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne, hvV⟩, hvbad⟩
    have hcard : 1 ≤ badCount (V.erase vj) δ (endpointTime vj δ m) :=
      Finset.card_pos.mpr ⟨v, hv_in⟩
    have hcardR : (1 : ℝ) ≤ (badCount (V.erase vj) δ (endpointTime vj δ m) : ℝ) := by
      exact_mod_cast hcard
    have hWm := hW_nn m hm
    nlinarith
  have hsum := Finset.sum_le_sum hge
  linarith

/-- Damped Riesz product weight `∏ v ∈ S, (1 - α * cos(2π v t))`. -/
noncomputable def dampedRiesz (S : Finset ℕ) (α t : ℝ) : ℝ :=
  ∏ v ∈ S, (1 - α * Real.cos (2 * Real.pi * (v : ℝ) * t))

/-- **Unconditional Non-Negativity of Damped Riesz Weights**:
    For ANY finite set of speeds `S` and any damping `|α| ≤ 1`, `dampedRiesz S α t ≥ 0`. -/
theorem damped_riesz_nonneg (S : Finset ℕ) {α : ℝ} (hα : |α| ≤ 1) (t : ℝ) :
    0 ≤ dampedRiesz S α t := by
  unfold dampedRiesz
  refine Finset.prod_nonneg fun v _ => ?_
  have hcos : |Real.cos (2 * Real.pi * (v : ℝ) * t)| ≤ 1 := Real.abs_cos_le_one _
  have hprod : |α * Real.cos (2 * Real.pi * (v : ℝ) * t)| ≤ 1 := by
    rw [abs_mul]
    calc |α| * |Real.cos (2 * Real.pi * (v : ℝ) * t)|
        ≤ 1 * 1 := mul_le_mul hα hcos (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hle : α * Real.cos (2 * Real.pi * (v : ℝ) * t) ≤ 1 := (abs_le.mp hprod).2
  linarith

/-- **General-`k` `L²/L³` Hölder Excess Inequality** (purely algebraic, zero `√`):
    For any finite weighted nonnegative family `(w_i, x_i)`,
      `(∑ i ∈ s, w_i * x_i^2)^2 ≤ (∑ i ∈ s, w_i * x_i) * (∑ i ∈ s, w_i * x_i^3)`. -/
theorem holder_L1_from_L2_L3 {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, w i * (x i) ^ 2) ^ 2 ≤
      (∑ i ∈ s, w i * x i) * (∑ i ∈ s, w i * (x i) ^ 3) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * x i * x j * (x i - x j) ^ 2 := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have hwi := hw i hi
    have hwj := hw j hj
    have hxi := hx i hi
    have hxj := hx j hj
    positivity
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * x i * x j * (x i - x j) ^ 2 =
        2 * ((∑ i ∈ s, w i * x i) * (∑ i ∈ s, w i * (x i) ^ 3) -
             (∑ i ∈ s, w i * (x i) ^ 2) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, w i * w j * x i * x j * (x i - x j) ^ 2 =
        (w i * (x i) ^ 3) * (∑ j ∈ s, w j * x j) -
        (2 * (w i * (x i) ^ 2)) * (∑ j ∈ s, w j * (x j) ^ 2) +
        (w i * x i) * (∑ j ∈ s, w j * (x j) ^ 3) := by
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

#print axioms endpoint_self_safe
#print axioms endpoint_weighted_witness
#print axioms damped_riesz_nonneg
#print axioms holder_L1_from_L2_L3

end LonelyRunner.EndpointRieszBridge
