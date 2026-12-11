import LrcMathlib.DilationSpillover
import LrcMathlib.ToricMeasureBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Continuous Lebesgue-Measure Spillover Bridge (Hu & Jing §4)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

Lifts our algebraic `DilationSpillover.dilation_intersection_mono` directly onto
actual Mathlib4 Lebesgue measure (`MeasureTheory.volume` on `ℝ`):
1. `biInter_centered_Icc_eq`: `⋂ i ∈ S, [c i - δ*r i, c i + δ*r i] = [sup' (c - δr), inf' (c + δr)]`.
2. `volume_biInter_centered_eq`: exact Lebesgue measure of the intersection equals
   `ENNReal.ofReal (centeredInterLen S hS c r δ)`.
3. `volume_biInter_dilation_mono`: for ANY nonempty finite family of centered intervals,
   `volume (⋂ i ∈ S, I_i(δ₁)) / ENNReal.ofReal δ₁ ≤ volume (⋂ i ∈ S, I_i(δ₂)) / ENNReal.ofReal δ₂`
   for all `0 < δ₁ ≤ δ₂`.
4. `volume_union_add_inter_centered`: exact Lebesgue inclusion-exclusion identity for
   two centered intervals.
-/

namespace LonelyRunner.ContinuousSpillover

open MeasureTheory LonelyRunner.DilationSpillover

/-- The intersection of a nonempty finite family of closed intervals `[c i - δ r i, c i + δ r i]`
    is the single closed interval `[sup' (c i - δ r i), inf' (c i + δ r i)]`. -/
theorem biInter_centered_Icc_eq {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (c r : ι → ℝ) (δ : ℝ) :
    (⋂ i ∈ S, Set.Icc (c i - δ * r i) (c i + δ * r i)) =
      Set.Icc (S.sup' hS (fun i => c i - δ * r i)) (S.inf' hS (fun i => c i + δ * r i)) := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Icc, Finset.sup'_le_iff, Finset.le_inf'_iff]
  constructor
  · intro h
    exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  · intro ⟨h1, h2⟩ i hi
    exact ⟨h1 i hi, h2 i hi⟩

/-- Exact Lebesgue measure of the intersection of any nonempty finite family of centered intervals. -/
theorem volume_biInter_centered_eq {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (c r : ι → ℝ) (δ : ℝ) :
    volume (⋂ i ∈ S, Set.Icc (c i - δ * r i) (c i + δ * r i)) =
      ENNReal.ofReal (centeredInterLen S hS c r δ) := by
  rw [biInter_centered_Icc_eq, Real.volume_Icc]
  unfold centeredInterLen
  have hmax : ENNReal.ofReal (max 0 (S.inf' hS (fun i => c i + δ * r i) -
      S.sup' hS (fun i => c i - δ * r i))) =
      ENNReal.ofReal (S.inf' hS (fun i => c i + δ * r i) -
      S.sup' hS (fun i => c i - δ * r i)) := by
    rcases le_total 0 (S.inf' hS (fun i => c i + δ * r i) -
        S.sup' hS (fun i => c i - δ * r i)) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  rw [hmax]

/-- **Continuous Lebesgue-Measure Dilation Monotonicity Theorem**:
    For ANY nonempty finite family of centered intervals `I_i(δ) = [c i - δ * r i, c i + δ * r i]`
    and any `0 < δ₁ ≤ δ₂`,
      `volume (⋂ i ∈ S, I_i(δ₁)) / ENNReal.ofReal δ₁ ≤ volume (⋂ i ∈ S, I_i(δ₂)) / ENNReal.ofReal δ₂`. -/
theorem volume_biInter_dilation_mono {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (c r : ι → ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    volume (⋂ i ∈ S, Set.Icc (c i - δ₁ * r i) (c i + δ₁ * r i)) / ENNReal.ofReal δ₁ ≤
      volume (⋂ i ∈ S, Set.Icc (c i - δ₂ * r i) (c i + δ₂ * r i)) / ENNReal.ofReal δ₂ := by
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
  rw [volume_biInter_centered_eq S hS, volume_biInter_centered_eq S hS]
  rw [← ENNReal.ofReal_div_of_pos hδ₁, ← ENNReal.ofReal_div_of_pos hδ₂]
  exact ENNReal.ofReal_le_ofReal (dilation_intersection_mono S hS c r hδ₁ hle)

/-- Exact Lebesgue inclusion-exclusion identity for two centered closed intervals. -/
theorem volume_union_add_inter_centered (c₁ r₁ c₂ r₂ : ℝ) :
    volume (Set.Icc (c₁ - r₁) (c₁ + r₁) ∪ Set.Icc (c₂ - r₂) (c₂ + r₂)) +
      volume (Set.Icc (c₁ - r₁) (c₁ + r₁) ∩ Set.Icc (c₂ - r₂) (c₂ + r₂)) =
      volume (Set.Icc (c₁ - r₁) (c₁ + r₁)) + volume (Set.Icc (c₂ - r₂) (c₂ + r₂)) :=
  measure_union_add_inter (Set.Icc (c₁ - r₁) (c₁ + r₁)) measurableSet_Icc

#print axioms volume_biInter_centered_eq
#print axioms volume_biInter_dilation_mono
#print axioms volume_union_add_inter_centered

end LonelyRunner.ContinuousSpillover
