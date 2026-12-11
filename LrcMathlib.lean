import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lonely Runner Conjecture — Mathlib4 Core Module (Lean 4.36.0)

Verified with Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.
Contains:
1. `distToInt`: exact distance `‖x‖ = min (Int.fract x) (1 - Int.fract x)` on `ℝ`.
2. `narrow_span_lonely_real`: for ANY `k ≥ 1` and ANY positive integer speed set `V`
   satisfying `vmin ≤ v ≤ k * vmin`, there exists `t ∈ ℝ` such that
   `∀ v ∈ V, distToInt (t * v) ≥ 1 / (k + 1)`.
3. `exp_spillover_identity`: exact commutative ring identity
   `q ^ a = 1 - (1 - q) * a + (1 - q) ^ 2 * ∑ j ∈ Finset.range a, q ^ j * (a - 1 - j)`.
4. `exp_spillover_monotonicity_real`: real-valued monotonicity law for
   `δ ↦ (1 - Z(δ)) / δ` from Hu–Jing layerwise monotonicity.
-/

namespace LonelyRunner

/-- Distance from a real number `x` to the nearest integer: `min {x} (1 - {x})`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

theorem distToInt_eq_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    distToInt x = min x (1 - x) := by
  unfold distToInt
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]

/-- **Narrow-Span Theorem on `ℝ` (General `n = k + 1`)**:
    For every `k ≥ 1` and every `vmin ≥ 1`, if every speed `v ∈ V` satisfies
    `vmin ≤ v ≤ k * vmin`, then `t = 1 / ((k + 1) * vmin)` is an exact lonely time
    satisfying `distToInt (t * v) ≥ 1 / (k + 1)` for all `v ∈ V`. -/
theorem narrow_span_lonely_real
    (k vmin : ℕ) (hk : 1 ≤ k) (hmin : 1 ≤ vmin)
    (V : Finset ℕ) (hV : ∀ v ∈ V, vmin ≤ v ∧ v ≤ k * vmin) :
    ∃ t : ℝ, ∀ v ∈ V, (1 : ℝ) / ((k : ℝ) + 1) ≤ distToInt (t * (v : ℝ)) := by
  refine ⟨(1 : ℝ) / (((k : ℝ) + 1) * (vmin : ℝ)), ?_⟩
  intro v hv
  obtain ⟨hlo, hhi⟩ := hV v hv
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmin_pos : (0 : ℝ) < (vmin : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((k : ℝ) + 1) * (vmin : ℝ) := mul_pos hk_pos hmin_pos
  have hv_lo : (vmin : ℝ) ≤ (v : ℝ) := by exact_mod_cast hlo
  have hv_hi : (v : ℝ) ≤ (k : ℝ) * (vmin : ℝ) := by exact_mod_cast hhi
  have hx_eq : (1 : ℝ) / (((k : ℝ) + 1) * (vmin : ℝ)) * (v : ℝ) =
      (v : ℝ) / (((k : ℝ) + 1) * (vmin : ℝ)) := by ring
  have hx0 : 0 ≤ (v : ℝ) / (((k : ℝ) + 1) * (vmin : ℝ)) := by positivity
  have hx_lt1 : (v : ℝ) / (((k : ℝ) + 1) * (vmin : ℝ)) < 1 := by
    rw [div_lt_one hden_pos]
    nlinarith
  rw [hx_eq, distToInt_eq_of_mem_Icc hx0 hx_lt1]
  rw [le_min_iff]
  constructor
  · rw [div_le_div_iff₀ hk_pos hden_pos]
    nlinarith
  · have h1sub : 1 - (v : ℝ) / (((k : ℝ) + 1) * (vmin : ℝ)) =
        (((k : ℝ) + 1) * (vmin : ℝ) - (v : ℝ)) / (((k : ℝ) + 1) * (vmin : ℝ)) := by
      field_simp [hden_pos.ne']
    rw [h1sub, div_le_div_iff₀ hk_pos hden_pos]
    nlinarith

/-- Helper: geometric sum identity over any `CommRing`. -/
theorem geom_sum_one_sub {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (1 - q) * (∑ j ∈ Finset.range n, q ^ j) = 1 - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Helper: recursion for `∑ j ∈ Finset.range a, q ^ j * (a - 1 - j)`. -/
theorem spillover_sum_succ {R : Type*} [CommRing R] (q : R) (a : ℕ) :
    (∑ j ∈ Finset.range (a + 1), q ^ j * ((a - j : ℕ) : R)) =
      (∑ j ∈ Finset.range a, q ^ j * ((a - 1 - j : ℕ) : R)) +
      (∑ j ∈ Finset.range a, q ^ j) := by
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt : j < a := Finset.mem_range.mp hj
  have hnat : a - j = (a - 1 - j) + 1 := by omega
  rw [hnat, Nat.cast_add, Nat.cast_one]
  ring

/-- **Exact Exponential Spillover Identity over any `CommRing`**:
    `q ^ a = 1 - (1 - q) * a + (1 - q) ^ 2 * ∑_{j=0}^{a-1} q ^ j * (a - 1 - j)`. -/
theorem exp_spillover_identity {R : Type*} [CommRing R] (q : R) (a : ℕ) :
    q ^ a = 1 - (1 - q) * (a : R) +
      (1 - q) ^ 2 * (∑ j ∈ Finset.range a, q ^ j * ((a - 1 - j : ℕ) : R)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hrec : (∑ j ∈ Finset.range (a + 1), q ^ j * ((a + 1 - 1 - j : ℕ) : R)) =
        (∑ j ∈ Finset.range a, q ^ j * ((a - 1 - j : ℕ) : R)) +
        (∑ j ∈ Finset.range a, q ^ j) := by
      simpa using spillover_sum_succ q a
    rw [hrec, mul_add]
    have hgeom : (1 - q) ^ 2 * (∑ j ∈ Finset.range a, q ^ j) = (1 - q) * (1 - q ^ a) := by
      calc (1 - q) ^ 2 * (∑ j ∈ Finset.range a, q ^ j)
          = (1 - q) * ((1 - q) * (∑ j ∈ Finset.range a, q ^ j)) := by ring
        _ = (1 - q) * (1 - q ^ a) := by rw [geom_sum_one_sub]
    rw [hgeom, Nat.cast_add, Nat.cast_one]
    have hpow : q ^ (a + 1) = q ^ a * q := pow_succ q a
    rw [hpow]
    rw [ih]; ring

/-- **Real-Valued Exponential Spillover Monotonicity Law**:
    If `(1 - Z(δ)) / δ = 2 * k * (1 - q) - (1 - q)^2 * S(δ)` where `S(δ)` is
    monotone non-decreasing in `δ`, then `δ ↦ (1 - Z(δ)) / δ` is non-increasing. -/
theorem exp_spillover_monotonicity_real
    (k : ℕ) (q : ℝ) (Z S : ℝ → ℝ)
    (hrep : ∀ δ : ℝ, 0 < δ → (1 - Z δ) / δ = 2 * (k : ℝ) * (1 - q) - (1 - q) ^ 2 * S δ)
    (hS : ∀ d1 d2 : ℝ, 0 < d1 → d1 ≤ d2 → S d1 ≤ S d2)
    {d1 d2 : ℝ} (hd1 : 0 < d1) (hle : d1 ≤ d2) :
    (1 - Z d2) / d2 ≤ (1 - Z d1) / d1 := by
  have hd2 : 0 < d2 := lt_of_lt_of_le hd1 hle
  rw [hrep d1 hd1, hrep d2 hd2]
  have hsq : 0 ≤ (1 - q) ^ 2 := sq_nonneg (1 - q)
  have hSm : S d1 ≤ S d2 := hS d1 d2 hd1 hle
  nlinarith

#print axioms narrow_span_lonely_real
#print axioms exp_spillover_identity
#print axioms exp_spillover_monotonicity_real

end LonelyRunner
