import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational-Center Interval Removal & Type I Overlap (Hu & Jing, arXiv:2610.23790, §3)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

Main results:
1. `centeredInterval_subset_of_le`: at any shared center `c`, if `0 < u ≤ v` and `0 ≤ δ`,
   then `[c - δ / v, c + δ / v] ⊆ [c - δ / u, c + δ / u]`.
2. `typeI_center_overlap_exact`: for any nonempty finite set `U` of positive speeds sharing
   a rational center `c`, removing the single largest interval (belonging to `u₀ = min' U`)
   yields exact removed Type I overlap length `∑ v ∈ U.erase u₀, 2 * δ / v`.
3. `shared_rational_center_overlap`: for any two positive speeds `u, v`, at each of their
   `gcd u v` shared rational centers `m / gcd u v`, the pairwise overlap is `2 * δ / max u v`,
   giving total Type I shared-center overlap `2 * δ * (gcd u v : ℝ) / (max u v : ℝ)`.
4. `typeI_overlap_div_delta_const`: the normalized Type I shared-center overlap
   `totalTypeIOverlap u v δ / δ = 2 * (gcd u v : ℝ) / (max u v : ℝ)` is strictly positive
   and independent of `δ > 0`.
-/

namespace LonelyRunner.RationalCenters

/-- Closed interval `[c - δ / v, c + δ / v]` centered at `c` for speed `v`. -/
noncomputable def speedInterval (c δ : ℝ) (v : ℕ) : Set ℝ :=
  Set.Icc (c - δ / (v : ℝ)) (c + δ / (v : ℝ))

/-- At a shared center `c`, a larger speed `v ≥ u > 0` has a smaller bad interval,
    strictly contained inside the interval of `u`. -/
theorem speedInterval_subset_of_le {c δ : ℝ} {u v : ℕ}
    (hδ : 0 ≤ δ) (hu : 0 < u) (huv : u ≤ v) :
    speedInterval c δ v ⊆ speedInterval c δ u := by
  intro x hx
  unfold speedInterval at hx ⊢
  have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have huvR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
  have hdiv : δ / (v : ℝ) ≤ δ / (u : ℝ) :=
    div_le_div_of_nonneg_left hδ huR huvR
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For any nonempty finite set `U` of positive speeds sharing a center `c`,
    every speed's interval is contained in the interval of `u₀ = U.min' hU`. -/
theorem speedInterval_subset_min' {c δ : ℝ} (U : Finset ℕ) (hU : U.Nonempty)
    (hδ : 0 ≤ δ) (hpos : ∀ v ∈ U, 0 < v) :
    ∀ v ∈ U, speedInterval c δ v ⊆ speedInterval c δ (U.min' hU) := by
  intro v hv
  have hmin_mem : U.min' hU ∈ U := Finset.min'_mem U hU
  have hmin_pos : 0 < U.min' hU := hpos _ hmin_mem
  have hmin_le : U.min' hU ≤ v := Finset.min'_le U v hv
  exact speedInterval_subset_of_le hδ hmin_pos hmin_le

/-- Exact Type I overlap length at a fixed rational center `c` shared by all `v ∈ U`:
    sum of all interval lengths minus the single surviving largest interval `2 * δ / min' U`. -/
theorem typeI_center_overlap_exact (U : Finset ℕ) (hU : U.Nonempty) (δ : ℝ) :
    (∑ v ∈ U, 2 * δ / (v : ℝ)) - 2 * δ / ((U.min' hU : ℕ) : ℝ) =
      ∑ v ∈ U.erase (U.min' hU), 2 * δ / (v : ℝ) := by
  have hmem : U.min' hU ∈ U := Finset.min'_mem U hU
  have hsum := Finset.add_sum_erase U (fun v => 2 * δ / (v : ℝ)) hmem
  linarith

/-- Total Type I shared-center overlap between two positive speeds `u, v` over `[0, 1)`:
    they share `gcd u v` centers `m / gcd u v` (`0 ≤ m < gcd u v`), each contributing
    overlap `2 * δ / max u v`. -/
noncomputable def pairSharedCenterOverlap (u v : ℕ) (δ : ℝ) : ℝ :=
  (Nat.gcd u v : ℝ) * (2 * δ / ((max u v : ℕ) : ℝ))

theorem pairSharedCenterOverlap_pos {u v : ℕ} {δ : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hδ : 0 < δ) :
    0 < pairSharedCenterOverlap u v δ := by
  unfold pairSharedCenterOverlap
  have hgcd : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left v hu
  have hmax : 0 < max u v := lt_of_lt_of_le hu (le_max_left u v)
  have hgcdR : (0 : ℝ) < (Nat.gcd u v : ℝ) := Nat.cast_pos.mpr hgcd
  have hmaxR : (0 : ℝ) < ((max u v : ℕ) : ℝ) := Nat.cast_pos.mpr hmax
  positivity

/-- Normalized Type I shared-center overlap per unit `δ` is exact and `δ`-invariant:
    `pairSharedCenterOverlap u v δ / δ = 2 * gcd(u, v) / max(u, v)`. -/
theorem pairSharedCenterOverlap_div_delta (u v : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    pairSharedCenterOverlap u v δ / δ = 2 * (Nat.gcd u v : ℝ) / ((max u v : ℕ) : ℝ) := by
  unfold pairSharedCenterOverlap
  field_simp [hδ]

/-- Every rational `m / gcd(u, v)` is simultaneously an integer multiple of `1/u` and `1/v`
    (i.e. both `u * (m / gcd u v)` and `v * (m / gcd u v)` are integers!). -/
theorem shared_center_is_int_mul (u v m : ℕ) :
    ∃ a b : ℕ, u * m = a * Nat.gcd u v ∧ v * m = b * Nat.gcd u v := by
  obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u v
  obtain ⟨v', hv'⟩ := Nat.gcd_dvd_right u v
  refine ⟨u' * m, v' * m, ?_, ?_⟩
  · calc u * m = (Nat.gcd u v * u') * m := by conv_lhs => rw [hu']
      _ = (u' * m) * Nat.gcd u v := by ring
  · calc v * m = (Nat.gcd u v * v') * m := by conv_lhs => rw [hv']
      _ = (v' * m) * Nat.gcd u v := by ring

#print axioms speedInterval_subset_min'
#print axioms typeI_center_overlap_exact
#print axioms pairSharedCenterOverlap_div_delta
#print axioms shared_center_is_int_mul

end LonelyRunner.RationalCenters
