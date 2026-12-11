import LrcMathlib
import LrcMathlib.DilationSpillover
import LrcMathlib.RationalCenters
import LrcMathlib.LevelExcess
import LrcMathlib.RationalBox
import LrcMathlib.ToricMeasureBridge
import LrcMathlib.ValuationConcentration
import LrcMathlib.ContinuousSpillover

/-!
# End-to-End Hu–Jing General-n Analytical Bridge (`HuJingBridge.lean`)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

Connects all 8 verified modules into end-to-end cross-module theorems:
1. `valuation_concentration_to_gcd_overlap`: bridges `ValuationConcentration` (§6) directly
   into `RationalCenters` (§3), bounding normalized Type I shared-center overlap from below by
   `2 * (∏ p ∈ P, p ^ min (v_p(u)) (v_p(v))) / max(u, v)`.
2. `valuation_bucket_pigeonhole`: extracts a concrete dominant `p`-adic valuation bucket
   `e ∈ E` with `|V| ≤ |E| * |V_e|` (directly feeding `RationalBox.rational_box_beats_half_k`).
3. `continuous_measure_lonely_from_excess`: bridges `LevelExcess.master_excess_to_lonely_gap`
   (§4) directly into `ToricMeasureBridge.exists_not_mem_of_volume_lt_one`, proving the
   existence of an actual real lonely time `t ∈ [0, 1)` outside any bad set `E` whose
   Lebesgue measure satisfies `volume E ≤ ENNReal.ofReal cov` under excess `≥ (2kc/(1+c))δ`.
-/

namespace LonelyRunner.HuJingBridge

open MeasureTheory
open LonelyRunner.RationalCenters
open LonelyRunner.LevelExcess
open LonelyRunner.ToricMeasureBridge
open LonelyRunner.ValuationConcentration

/-- **Cross-Module Bridge 1 (§6 → §3)**:
    Shared prime valuations across any finite prime set `P` directly lower-bound the
    normalized Type I shared-center overlap of two positive speeds `u, v`. -/
theorem valuation_concentration_to_gcd_overlap (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {u v : ℕ} (hu : 0 < u) {δ : ℝ} (hδ : 0 < δ) :
    (2 : ℝ) * ((∏ p ∈ P, p ^ min (u.factorization p) (v.factorization p) : ℕ) : ℝ) /
        ((max u v : ℕ) : ℝ) ≤
      pairSharedCenterOverlap u v δ / δ := by
  rw [pairSharedCenterOverlap_div_delta u v hδ.ne']
  have hgcd : (∏ p ∈ P, p ^ min (u.factorization p) (v.factorization p)) ≤ Nat.gcd u v :=
    gcd_ge_prod_min_factorization P hP hu
  have hgcdR : ((∏ p ∈ P, p ^ min (u.factorization p) (v.factorization p) : ℕ) : ℝ) ≤
      (Nat.gcd u v : ℝ) := by exact_mod_cast hgcd
  have hmax_pos : (0 : ℝ) < ((max u v : ℕ) : ℝ) := by
    have : 0 < max u v := lt_of_lt_of_le hu (le_max_left _ _)
    exact_mod_cast this
  exact div_le_div_of_nonneg_right (by linarith) hmax_pos.le

/-- **Cross-Module Bridge 2 (§6 → §5)**:
    Pigeonhole extraction of a concrete dominant valuation bucket `e ∈ E` with
    `|V| ≤ |E| * |{v ∈ V | f v = e}|`, ready to feed `RationalBox.rational_box_beats_half_k`. -/
theorem valuation_bucket_pigeonhole (V E : Finset ℕ) (hE : E.Nonempty) (f : ℕ → ℕ)
    (hmap : ∀ v ∈ V, f v ∈ E) :
    ∃ e ∈ E, V.card ≤ E.card * (V.filter (fun v => f v = e)).card := by
  by_contra h
  push Not at h
  have hsum : ∑ e ∈ E, (V.filter (fun v => f v = e)).card * E.card < ∑ _e ∈ E, V.card := by
    refine Finset.sum_lt_sum_of_nonempty hE fun e he => ?_
    have hlt := h e he
    simpa [Nat.mul_comm] using hlt
  have hpart : V.card = ∑ e ∈ E, (V.filter (fun v => f v = e)).card :=
    Finset.card_eq_sum_card_fiberwise (s := V) (t := E) (f := f) hmap
  rw [← Finset.sum_mul, ← hpart, Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hsum
  exact lt_irrefl _ hsum

/-- **Cross-Module Bridge 3 (§4 → Real Lebesgue Measure)**:
    Any bad set `E ⊆ ℝ` with Lebesgue measure `volume E ≤ ENNReal.ofReal cov` where
    `cov + excess = 2kδ` and `excess ≥ (2kc/(1+c))δ` for `0 < δ < (1+c)/(2k)` leaves
    an actual lonely time `t ∈ [0, 1)` outside `E`. -/
theorem continuous_measure_lonely_from_excess {E : Set ℝ} {k : ℕ} (hk : 1 ≤ k)
    {c δ cov excess : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hδ_lt : δ < (1 + c) / (2 * (k : ℝ)))
    (hsum : cov + excess = 2 * (k : ℝ) * δ)
    (hexcess : (2 * (k : ℝ) * c / (1 + c)) * δ ≤ excess)
    (hvol : volume E ≤ ENNReal.ofReal cov) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, t ∉ E := by
  have hcov_lt : cov < 1 :=
    master_excess_to_lonely_gap k hk hc.le hδ hsum hexcess hδ_lt
  have hvol_lt : volume E < 1 := by
    calc volume E ≤ ENNReal.ofReal cov := hvol
      _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hcov_lt
      _ = 1 := ENNReal.ofReal_one
  exact exists_not_mem_of_volume_lt_one hvol_lt

#print axioms valuation_concentration_to_gcd_overlap
#print axioms valuation_bucket_pigeonhole
#print axioms continuous_measure_lonely_from_excess

end LonelyRunner.HuJingBridge
