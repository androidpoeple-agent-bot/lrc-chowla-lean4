import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lebesgue Measure Bridge on `ℝ` for Bad Intervals

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

Connects our algebraic interval-length bounds to Mathlib4's actual Lebesgue measure
`MeasureTheory.volume`:
1. `volume_centered_Icc`: `volume (Set.Icc (c - r) (c + r)) = ENNReal.ofReal (2 * r)` for `0 ≤ r`.
2. `volume_biUnion_centered_le`: for any finite family of centered intervals,
   `volume (⋃ i ∈ S, Set.Icc (c i - r i) (c i + r i)) ≤ ∑ i ∈ S, ENNReal.ofReal (2 * r i)`.
3. `exists_not_mem_of_volume_lt_one`: if `E ⊆ Set.Ico (0 : ℝ) 1` has `volume E < 1`,
   then `∃ t ∈ Set.Ico (0 : ℝ) 1, t ∉ E` (existence of a lonely time from `cov < 1`!).
-/

namespace LonelyRunner.ToricMeasureBridge

open MeasureTheory

/-- Exact Lebesgue measure of a centered closed interval `[c - r, c + r]` is `2 * r`. -/
theorem volume_centered_Icc (c : ℝ) {r : ℝ} (_hr : 0 ≤ r) :
    volume (Set.Icc (c - r) (c + r)) = ENNReal.ofReal (2 * r) := by
  rw [Real.volume_Icc]
  have hsub : (c + r) - (c - r) = 2 * r := by ring
  rw [hsub]

/-- Finite union bound in actual Lebesgue measure for centered intervals. -/
theorem volume_biUnion_centered_le {ι : Type*} (S : Finset ι) (c r : ι → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i) :
    volume (⋃ i ∈ S, Set.Icc (c i - r i) (c i + r i)) ≤
      ∑ i ∈ S, ENNReal.ofReal (2 * r i) := by
  calc volume (⋃ i ∈ S, Set.Icc (c i - r i) (c i + r i))
      ≤ ∑ i ∈ S, volume (Set.Icc (c i - r i) (c i + r i)) := measure_biUnion_finset_le S _
    _ = ∑ i ∈ S, ENNReal.ofReal (2 * r i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact volume_centered_Icc (c i) (hr i hi)

/-- **Master Existence Bridge**: If a bad set `E ⊆ [0, 1)` has Lebesgue measure strictly
    less than `1`, then there EXISTS a real time `t ∈ [0, 1)` outside `E`! -/
theorem exists_not_mem_of_volume_lt_one {E : Set ℝ}
    (hvol : volume E < 1) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, t ∉ E := by
  by_contra h
  push_neg at h
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ E := fun t ht => h t ht
  have hle : volume (Set.Ico (0 : ℝ) 1) ≤ volume E := measure_mono hsub
  have h1 : volume (Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ico]
    norm_num
  rw [h1] at hle
  exact not_lt_of_ge hle hvol

#print axioms volume_centered_Icc
#print axioms volume_biUnion_centered_le
#print axioms exists_not_mem_of_volume_lt_one

end LonelyRunner.ToricMeasureBridge
