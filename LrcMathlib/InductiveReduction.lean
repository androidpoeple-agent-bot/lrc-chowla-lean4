import LrcMathlib
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive Reduction Engine for the Lonely Runner Conjecture (`InductiveReduction.lean`)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

Formalizes the core `k - 1 → k` inductive mechanisms for attacking the full `1 / (k + 1)`
Lonely Runner Conjecture:

1. `distToInt_neg`: exact `t = 0` reflection symmetry `distToInt (-x) = distToInt x`
   (the exact symmetry present in LRC and broken in Shifted LRC).
2. `distToInt_prejump_invariant`: exact periodicity of `distToInt` under pre-jump shifts
   `t ↦ t + (h : ℝ) / (g : ℝ)` whenever `g ∣ v`.
3. `distToInt_sub_abs_le`: `1`-Lipschitz property `distToInt y - |x - y| ≤ distToInt x`.
4. `safe_arc_margin_transfer`: if `t₀` satisfies `distToInt (t₀ * v) ≥ 1 / k` for all
   `v ∈ V` with `v ≤ M`, then EVERY point `t` in the closed safe arc
   `[t₀ - 1/(k*(k+1)*M), t₀ + 1/(k*(k+1)*M)]` satisfies `distToInt (t * v) ≥ 1 / (k + 1)`.
5. `exists_in_arc_far_from_zero` & `lacunary_jump_inductive_step` (**Full `1/(k+1)`
   Fast-Runner Inductive Step**): for ANY `k ≥ 2`, if `V` has a witness `t₀` at `1 / k`
   with `∀ v ∈ V, v ≤ M`, and the new runner satisfies `k * M ≤ w`, then `∃ t : ℝ`
   witnessing `distToInt (t * v) ≥ 1 / (k + 1)` for ALL `v ∈ insert w V`!
6. `exists_prejump_far_from_zero` & `prejump_coprime_inductive_step` (**Full `1/(k+1)`
   Common-Factor Inductive Step**): for ANY `k ≥ 3`, if `V` has a witness `t₀` at `1 / (k + 1)`,
   every `v ∈ V` is divisible by `g ≥ 2`, and `Nat.Coprime w g`, then `∃ t : ℝ` witnessing
   `distToInt (t * v) ≥ 1 / (k + 1)` for ALL `v ∈ insert w V`!
-/

namespace LonelyRunner.InductiveReduction

open LonelyRunner

/-- `distToInt` is invariant under adding any integer. -/
theorem distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + (m : ℝ)) = distToInt x := by
  unfold distToInt
  rw [Int.fract_add_intCast]

/-- Exact `t = 0` reflection symmetry: `distToInt (-x) = distToInt x`. -/
theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  unfold distToInt
  by_cases h : Int.fract x = 0
  · have hneg : Int.fract (-x) = 0 := by
      rw [Int.fract_eq_zero_iff] at h ⊢
      rcases h with ⟨m, hm⟩
      exact ⟨-m, by push_cast; linarith⟩
    rw [h, hneg]
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)
    have hneg : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg hpos.ne'
    rw [hneg]
    have : 1 - (1 - Int.fract x) = Int.fract x := by ring
    rw [this, min_comm]

/-- **Pre-Jump Invariance**: if `g ∣ v` and `g ≠ 0`, then shifting `t` by `h / g`
    leaves `distToInt (t * v)` completely unchanged. -/
theorem distToInt_prejump_invariant {g v : ℕ} (hg : g ≠ 0) (hdvd : g ∣ v) (t : ℝ) (h : ℕ) :
    distToInt ((t + (h : ℝ) / (g : ℝ)) * (v : ℝ)) = distToInt (t * (v : ℝ)) := by
  rcases hdvd with ⟨q, rfl⟩
  have hgr : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  have heq : (t + (h : ℝ) / (g : ℝ)) * ((g * q : ℕ) : ℝ) =
      t * ((g * q : ℕ) : ℝ) + ((h * q : ℕ) : ℤ) := by
    push_cast
    field_simp [hgr]
  rw [heq, distToInt_add_int]

/-- `distToInt x ≤ |x - m|` for every integer `m`. -/
theorem distToInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distToInt x ≤ |x - (m : ℝ)| := by
  unfold distToInt
  have hfr : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  rcases le_or_gt m ⌊x⌋ with hle | hgt
  · have hleR : (m : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hle
    have hnn : 0 ≤ x - (m : ℝ) := by
      have := Int.floor_le x
      linarith
    rw [abs_of_nonneg hnn]
    exact le_trans (min_le_left _ _) (by linarith)
  · have hge : ⌊x⌋ + 1 ≤ m := hgt
    have hgeR : (⌊x⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
    have hnp : x - (m : ℝ) ≤ 0 := by
      have := Int.lt_floor_add_one x
      linarith
    rw [abs_of_nonpos hnp]
    exact le_trans (min_le_right _ _) (by linarith)

/-- **1-Lipschitz Property of `distToInt`**: `distToInt y - |x - y| ≤ distToInt x`. -/
theorem distToInt_sub_abs_le (x y : ℝ) : distToInt y - |x - y| ≤ distToInt x := by
  have hfr : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  unfold distToInt
  rcases le_total (Int.fract x) (1 - Int.fract x) with h | h
  · rw [min_eq_left h]
    have h1 : distToInt y ≤ |y - (⌊x⌋ : ℝ)| := distToInt_le_abs_sub_int y ⌊x⌋
    have h2 : |y - (⌊x⌋ : ℝ)| ≤ |y - x| + |x - (⌊x⌋ : ℝ)| := by
      have : y - (⌊x⌋ : ℝ) = (y - x) + (x - (⌊x⌋ : ℝ)) := by ring
      rw [this]
      exact abs_add_le _ _
    have hxabs : |x - (⌊x⌋ : ℝ)| = x - (⌊x⌋ : ℝ) := abs_of_nonneg (by linarith)
    rw [abs_sub_comm y x, hxabs] at h2
    unfold distToInt at h1
    linarith
  · rw [min_eq_right h]
    have h1 : distToInt y ≤ |y - ((⌊x⌋ + 1 : ℤ) : ℝ)| := distToInt_le_abs_sub_int y (⌊x⌋ + 1)
    have h2 : |y - ((⌊x⌋ + 1 : ℤ) : ℝ)| ≤ |y - x| + |x - ((⌊x⌋ + 1 : ℤ) : ℝ)| := by
      have : y - ((⌊x⌋ + 1 : ℤ) : ℝ) = (y - x) + (x - ((⌊x⌋ + 1 : ℤ) : ℝ)) := by ring
      rw [this]
      exact abs_add_le _ _
    push_cast at h1 h2
    have hxabs : |x - ((⌊x⌋ : ℝ) + 1)| = -(x - ((⌊x⌋ : ℝ) + 1)) := abs_of_nonpos (by linarith)
    rw [abs_sub_comm y x, hxabs] at h2
    unfold distToInt at h1
    linarith

/-- **Safe-Arc Margin-Transfer Lemma (Inductive Slack)**:
    If `t₀` is lonely for `V` at threshold `1 / k` (`k ≥ 1`) and every `v ∈ V` satisfies `v ≤ M`,
    then EVERY time `t` within `|t - t₀| ≤ 1 / (k * (k + 1) * M)` stays lonely for ALL `v ∈ V`
    at the relaxed threshold `1 / (k + 1)`. -/
theorem safe_arc_margin_transfer {k M : ℕ} (hk : 1 ≤ k) (hM : 0 < M)
    (V : Finset ℕ) (hbound : ∀ v ∈ V, v ≤ M) {t₀ t : ℝ}
    (hIH : ∀ v ∈ V, (1 : ℝ) / (k : ℝ) ≤ distToInt (t₀ * (v : ℝ)))
    (harc : |t - t₀| ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1) * (M : ℝ))) :
    ∀ v ∈ V, (1 : ℝ) / ((k : ℝ) + 1) ≤ distToInt (t * (v : ℝ)) := by
  intro v hv
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hv_le : (v : ℝ) ≤ (M : ℝ) := by exact_mod_cast hbound v hv
  have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
  have hlip := distToInt_sub_abs_le (t * (v : ℝ)) (t₀ * (v : ℝ))
  have hdiff : |t * (v : ℝ) - t₀ * (v : ℝ)| ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    have hfac : t * (v : ℝ) - t₀ * (v : ℝ) = (t - t₀) * (v : ℝ) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hv_nn]
    calc |t - t₀| * (v : ℝ)
        ≤ (1 / ((k : ℝ) * ((k : ℝ) + 1) * (M : ℝ))) * (M : ℝ) := by
          apply mul_le_mul harc hv_le hv_nn
          positivity
      _ = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by field_simp [hM_pos.ne']
  have hgap : (1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    field_simp [hk_pos.ne', hk1_pos.ne']
    ring
  have hvIH := hIH v hv
  linarith

/-- **Fast-Runner Dodge Lemma**:
    For any `δ ∈ (0, 1/3]` (in particular `δ = 1/(k+1)` for `k ≥ 2`) and any positive speed `w`,
    every closed arc `[t₀ - δ/w, t₀ + δ/w]` contains a point `t` with `distToInt (t * w) ≥ δ`. -/
theorem exists_in_arc_far_from_zero {w : ℕ} (hw : 0 < w) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ3 : 3 * δ ≤ 1) (t₀ : ℝ) :
    ∃ t : ℝ, |t - t₀| ≤ δ / (w : ℝ) ∧ δ ≤ distToInt (t * (w : ℝ)) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  set x : ℝ := t₀ * (w : ℝ)
  by_cases hsafe : δ ≤ distToInt x
  · exact ⟨t₀, by simp; positivity, hsafe⟩
  · push Not at hsafe
    unfold distToInt at hsafe
    have hfr_nn : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hfr_lt : Int.fract x < 1 := Int.fract_lt_one x
    -- Either `Int.fract x < δ` or `1 - Int.fract x < δ`.
    rcases min_lt_iff.mp hsafe with hlow | hhigh
    · -- Shift right by `+ δ / w`: `fract(x + δ) = fract(x) + δ ∈ [δ, 2δ] ⊆ [δ, 1 - δ]`.
      refine ⟨t₀ + δ / (w : ℝ), ?_, ?_⟩
      · have : t₀ + δ / (w : ℝ) - t₀ = δ / (w : ℝ) := by ring
        rw [this, abs_of_nonneg (by positivity)]
      · have hmul : (t₀ + δ / (w : ℝ)) * (w : ℝ) = (Int.fract x + δ) + (⌊x⌋ : ℤ) := by
          have hfr : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
          simp only [x] at hfr ⊢
          field_simp [hw_pos.ne']
          linarith
        rw [hmul, distToInt_add_int]
        unfold distToInt
        have hself : Int.fract (Int.fract x + δ) = Int.fract x + δ :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hself]
        exact le_min (by linarith) (by linarith)
    · -- Shift left by `- δ / w`: `fract(x - δ) = fract(x) - δ ∈ [1 - 2δ, 1 - δ] ⊆ [δ, 1 - δ]`.
      refine ⟨t₀ - δ / (w : ℝ), ?_, ?_⟩
      · have : t₀ - δ / (w : ℝ) - t₀ = -(δ / (w : ℝ)) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      · have hmul : (t₀ - δ / (w : ℝ)) * (w : ℝ) = (Int.fract x - δ) + (⌊x⌋ : ℤ) := by
          have hfr : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
          simp only [x] at hfr ⊢
          field_simp [hw_pos.ne']
          linarith
        rw [hmul, distToInt_add_int]
        unfold distToInt
        have hself : Int.fract (Int.fract x - δ) = Int.fract x - δ :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hself]
        exact le_min (by linarith) (by linarith)

/-- **Full `1/(k+1)` Fast-Runner Inductive Step (for all `k ≥ 2`)**:
    Suppose `k ≥ 2`, `V` has a lonely witness `t₀` at threshold `1 / k` with `∀ v ∈ V, v ≤ M`,
    and the new runner satisfies `k * M ≤ w`. Then there exists `t : ℝ` witnessing
    `distToInt (t * v) ≥ 1 / (k + 1)` for ALL `v ∈ insert w V`! -/
theorem lacunary_jump_inductive_step {k M w : ℕ} (hk : 2 ≤ k) (hM : 0 < M)
    (V : Finset ℕ) (hbound : ∀ v ∈ V, v ≤ M) (hjump : k * M ≤ w)
    {t₀ : ℝ} (hIH : ∀ v ∈ V, (1 : ℝ) / (k : ℝ) ≤ distToInt (t₀ * (v : ℝ))) :
    ∃ t : ℝ, ∀ v ∈ insert w V, (1 : ℝ) / ((k : ℝ) + 1) ≤ distToInt (t * (v : ℝ)) := by
  have hk_pos : 0 < k := by omega
  have hw_pos : 0 < w := lt_of_lt_of_le (Nat.mul_pos hk_pos hM) hjump
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hδ3 : 3 * ((1 : ℝ) / ((k : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  obtain ⟨t, harc_w, hw_safe⟩ := exists_in_arc_far_from_zero hw_pos hδ0 hδ3 t₀
  have harc_V : |t - t₀| ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1) * (M : ℝ)) := by
    have hjumpR : (k : ℝ) * (M : ℝ) ≤ (w : ℝ) := by exact_mod_cast hjump
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hle : (1 / ((k : ℝ) + 1)) / (w : ℝ) ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1) * (M : ℝ)) := by
      rw [div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : ((k : ℝ) + 1) * ((k : ℝ) * (M : ℝ)) ≤ ((k : ℝ) + 1) * (w : ℝ) :=
        mul_le_mul_of_nonneg_left hjumpR (by linarith)
      linarith
    exact le_trans harc_w hle
  refine ⟨t, fun v hv => ?_⟩
  rcases Finset.mem_insert.mp hv with hv_eq | hvV
  · subst hv_eq; exact hw_safe
  · exact safe_arc_margin_transfer (by omega) hM V hbound hIH harc_V v hvV

/-- Helper: on a uniform `g`-point grid `{x + j/g | 0 ≤ j < g}` (`g ≥ 2`), some grid point
    lands in `[1/2 - 1/(2g), 1/2 + 1/(2g)]` mod 1, hence has `distToInt ≥ (g - 1) / (2 * g)`. -/
theorem exists_grid_shift_far_from_zero {g : ℕ} (hg : 2 ≤ g) (x : ℝ) :
    ∃ j ∈ Finset.range g,
      ((g : ℝ) - 1) / (2 * (g : ℝ)) ≤ distToInt (x + (j : ℝ) / (g : ℝ)) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by
    have : 0 < g := by omega
    exact_mod_cast this
  set y : ℝ := (1 / 2 - x) * (g : ℝ)
  set m : ℤ := round y
  set r : ℤ := m % (g : ℤ)
  have hg_int_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast (by omega : 0 < g)
  have hr_nn : 0 ≤ r := Int.emod_nonneg m hg_int_pos.ne'
  have hr_lt : r < (g : ℤ) := Int.emod_lt_of_pos m hg_int_pos
  set j : ℕ := r.toNat
  have hj_cast : (j : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hj_lt : j < g := by omega
  refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
  have hdiv : (m : ℝ) = ((m / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) + (j : ℝ) := by
    have hint : (g : ℤ) * (m / (g : ℤ)) + r = m := Int.mul_ediv_add_emod m (g : ℤ)
    have hcast : (g : ℝ) * ((m / (g : ℤ) : ℤ) : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hint
    have hjr : (j : ℝ) = (r : ℝ) := by exact_mod_cast hj_cast
    rw [hjr]
    linarith
  have hshift : x + (j : ℝ) / (g : ℝ) = (x + (m : ℝ) / (g : ℝ)) + (-(m / (g : ℤ)) : ℤ) := by
    push_cast
    field_simp [hg_pos.ne']
    linarith
  rw [hshift, distToInt_add_int]
  have hmy : |(m : ℝ) - y| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round y
  have hclose : |(x + (m : ℝ) / (g : ℝ)) - 1 / 2| ≤ 1 / (2 * (g : ℝ)) := by
    have heq : (x + (m : ℝ) / (g : ℝ)) - 1 / 2 = ((m : ℝ) - y) / (g : ℝ) := by
      simp only [y]
      field_simp [hg_pos.ne']
      ring
    rw [heq, abs_div, abs_of_pos hg_pos]
    calc |(m : ℝ) - y| / (g : ℝ)
        ≤ (1 / 2) / (g : ℝ) := div_le_div_of_nonneg_right hmy hg_pos.le
      _ = 1 / (2 * (g : ℝ)) := by ring
  have hhalf : distToInt ((1 : ℝ) / 2) = 1 / 2 := by
    unfold distToInt
    have hf : Int.fract ((1 : ℝ) / 2) = 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [hf]
    norm_num
  have hlip := distToInt_sub_abs_le (x + (m : ℝ) / (g : ℝ)) (1 / 2)
  rw [hhalf] at hlip
  have halg : (1 : ℝ) / 2 - 1 / (2 * (g : ℝ)) = ((g : ℝ) - 1) / (2 * (g : ℝ)) := by
    field_simp [hg_pos.ne']
  linarith

/-- **Coprime Pre-Jump Lattice Lemma**:
    If `g ≥ 2` and `Nat.Coprime w g`, then `{h * w mod g | 0 ≤ h < g}` covers all of `Finset.range g`,
    so some `h ∈ Finset.range g` pushes `x + h * w / g` to distance `≥ (g - 1) / (2 * g)` from `ℤ`. -/
theorem exists_prejump_far_from_zero {g w : ℕ} (hg : 2 ≤ g) (hcop : Nat.Coprime w g) (x : ℝ) :
    ∃ h ∈ Finset.range g,
      ((g : ℝ) - 1) / (2 * (g : ℝ)) ≤ distToInt (x + (h : ℝ) * (w : ℝ) / (g : ℝ)) := by
  obtain ⟨j, _, hdist⟩ := exists_grid_shift_far_from_zero hg x
  have hg_pos : 0 < g := by omega
  have hgr_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hbez := Nat.gcd_eq_gcd_ab w g
  rw [hcop.gcd_eq_one] at hbez
  simp only [Nat.cast_one] at hbez
  set a : ℤ := (j : ℤ) * Nat.gcdA w g
  set r : ℤ := a % (g : ℤ)
  have hg_int_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
  have hr_nn : 0 ≤ r := Int.emod_nonneg a hg_int_pos.ne'
  have hr_lt : r < (g : ℤ) := Int.emod_lt_of_pos a hg_int_pos
  set h : ℕ := r.toNat
  have hh_cast : (h : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hh_lt : h < g := by omega
  have hdvd : (g : ℤ) ∣ ((h : ℤ) * (w : ℤ) - (j : ℤ)) := by
    have h1 : (g : ℤ) ∣ (r - a) := by
      refine ⟨-(a / (g : ℤ)), ?_⟩
      have hdiv := Int.mul_ediv_add_emod a (g : ℤ)
      linarith
    have h2 : (g : ℤ) ∣ (a * (w : ℤ) - (j : ℤ)) := by
      refine ⟨-((j : ℤ) * Nat.gcdB w g), ?_⟩
      simp only [a]
      have hmul : (j : ℤ) * (1 : ℤ) =
          (j : ℤ) * ((w : ℤ) * Nat.gcdA w g + (g : ℤ) * Nat.gcdB w g) := by
        rw [← hbez]
      linarith
    have h3 : (h : ℤ) * (w : ℤ) - (j : ℤ) = (r - a) * (w : ℤ) + (a * (w : ℤ) - (j : ℤ)) := by
      rw [hh_cast]; ring
    rw [h3]
    exact dvd_add (dvd_mul_of_dvd_left h1 (w : ℤ)) h2
  rcases hdvd with ⟨q, hq⟩
  refine ⟨h, Finset.mem_range.mpr hh_lt, ?_⟩
  have hshift : x + (h : ℝ) * (w : ℝ) / (g : ℝ) = (x + (j : ℝ) / (g : ℝ)) + (q : ℝ) := by
    have hqR : (h : ℝ) * (w : ℝ) - (j : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq
    field_simp [hgr_pos.ne']
    linarith
  rw [hshift, distToInt_add_int]
  exact hdist

/-- **Full `1/(k+1)` Common-Factor Inductive Step (for all `k ≥ 3`)**:
    Suppose `k ≥ 3` and the first `k - 1` speeds `V` already admit a lonely time `t₀`
    at threshold `1 / (k + 1)` (in particular, whenever IH holds for `V` at `1 / k`).
    If all `v ∈ V` share a common factor `g ≥ 2` and the new speed `w` is coprime to `g`,
    then there exists `t : ℝ` satisfying `distToInt (t * v) ≥ 1 / (k + 1)` for ALL `v ∈ insert w V`. -/
theorem prejump_coprime_inductive_step {k g w : ℕ} (hk : 3 ≤ k) (hg : 2 ≤ g)
    (V : Finset ℕ) (hdvd : ∀ v ∈ V, g ∣ v) (hcop : Nat.Coprime w g)
    {t₀ : ℝ} (hIH : ∀ v ∈ V, (1 : ℝ) / ((k : ℝ) + 1) ≤ distToInt (t₀ * (v : ℝ))) :
    ∃ t : ℝ, ∀ v ∈ insert w V, (1 : ℝ) / ((k : ℝ) + 1) ≤ distToInt (t * (v : ℝ)) := by
  obtain ⟨h, _, hw⟩ := exists_prejump_far_from_zero hg hcop (t₀ * (w : ℝ))
  refine ⟨t₀ + (h : ℝ) / (g : ℝ), fun v hv => ?_⟩
  rcases Finset.mem_insert.mp hv with hv_eq | hvV
  · subst hv_eq
    have hmul : (t₀ + (h : ℝ) / (g : ℝ)) * (v : ℝ) = t₀ * (v : ℝ) + (h : ℝ) * (v : ℝ) / (g : ℝ) := by
      ring
    rw [hmul]
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hquarter : (1 : ℝ) / 4 ≤ ((g : ℝ) - 1) / (2 * (g : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have htarget : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact le_trans htarget (le_trans hquarter hw)
  · have hg_ne : g ≠ 0 := by omega
    rw [distToInt_prejump_invariant hg_ne (hdvd v hvV) t₀ h]
    exact hIH v hvV

#print axioms distToInt_neg
#print axioms safe_arc_margin_transfer
#print axioms exists_in_arc_far_from_zero
#print axioms lacunary_jump_inductive_step
#print axioms exists_prejump_far_from_zero
#print axioms prejump_coprime_inductive_step

end LonelyRunner.InductiveReduction
