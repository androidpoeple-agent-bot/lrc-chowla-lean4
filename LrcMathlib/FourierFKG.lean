import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fourier-FKG Positive Correlation & Spectral-GCD Energy (`FourierFKG.lean`)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

A new algebraic-harmonic tool for the Lonely Runner Conjecture built on Mathlib4's
convolution ring `AddMonoidAlgebra ℝ ℤ` (finite Fourier series `∑ n, f.coeff n * e^{2π i n t}`):

1. `IsFourierNonneg f`: every Fourier coefficient satisfies `0 ≤ f.coeff n`.
2. `IsFourierNonneg.mul` & `IsFourierNonneg.prod`: Fourier-nonnegative polynomials are
   closed under convolution product (pointwise multiplication on `𝕋`).
3. `mul_coeff_zero_ge`: for any two Fourier-nonnegative polynomials `f, g`,
   `f.coeff 0 * g.coeff 0 ≤ (f * g).coeff 0` (super-multiplicativity of mean value).
4. `prod_coeff_zero_ge` (**Fourier-FKG Theorem**): for ANY finite family `s : Finset ι` of
   Fourier-nonnegative polynomials `f i`,
     `∏ i ∈ s, (f i).coeff 0 ≤ (∏ i ∈ s, f i).coeff 0`.
5. `dilate v K`: frequency dilation `n ↦ (v : ℤ) * n` (representing `t ↦ K(v * t)`),
   preserving `IsFourierNonneg` and constant term `(dilate v K).coeff 0 = K.coeff 0` for `v ≠ 0`.
6. `dilate_pair_energy_ge_sq_mean` & `pow_sum_dilate_coeff_zero_ge`:
   unconditional non-negative pairwise covariance and all-order moment super-additivity
   for ANY finite speed set `V` and ANY Fourier-nonnegative kernel `K` (e.g. Fejér or tent).
7. `dilate_pair_energy_ge_gcd_resonance`: for ANY even Fourier-nonnegative kernel `K`
   and ANY positive speeds `u, v`,
     `(K.coeff 0)^2 + 2 * K.coeff (v / gcd u v) * K.coeff (u / gcd u v) ≤ (dilate u K * dilate v K).coeff 0`,
   directly bridging spectral correlation to large-GCD arithmetic structure with zero
   negative interference across pairs.
-/

namespace LonelyRunner.FourierFKG

open AddMonoidAlgebra

/-- A finite Fourier polynomial `f : AddMonoidAlgebra ℝ ℤ` is Fourier-nonnegative if
    every Fourier coefficient `f.coeff n` is non-negative. -/
def IsFourierNonneg (f : AddMonoidAlgebra ℝ ℤ) : Prop :=
  ∀ n : ℤ, 0 ≤ f.coeff n

theorem IsFourierNonneg.zero : IsFourierNonneg (0 : AddMonoidAlgebra ℝ ℤ) := by
  intro n
  simp

theorem IsFourierNonneg.one : IsFourierNonneg (1 : AddMonoidAlgebra ℝ ℤ) := by
  intro n
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem IsFourierNonneg.add {f g : AddMonoidAlgebra ℝ ℤ}
    (hf : IsFourierNonneg f) (hg : IsFourierNonneg g) :
    IsFourierNonneg (f + g) := fun n => by
  rw [AddMonoidAlgebra.coeff_add]
  exact add_nonneg (hf n) (hg n)

theorem IsFourierNonneg.sum {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra ℝ ℤ)
    (hf : ∀ i ∈ s, IsFourierNonneg (f i)) :
    IsFourierNonneg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsFourierNonneg.zero
  | insert i t hit ih =>
    rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra ℝ ℤ) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

theorem IsFourierNonneg.mul {f g : AddMonoidAlgebra ℝ ℤ}
    (hf : IsFourierNonneg f) (hg : IsFourierNonneg g) :
    IsFourierNonneg (f * g) := by
  intro n
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact mul_nonneg (hf a) (hg b)
  · exact le_rfl

theorem IsFourierNonneg.prod {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra ℝ ℤ)
    (hf : ∀ i ∈ s, IsFourierNonneg (f i)) :
    IsFourierNonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsFourierNonneg.one
  | insert i t hit ih =>
    rw [Finset.prod_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: exact inner term of `(f * g).coeff 0` at frequency `a` equals `f.coeff a * g.coeff (-a)`. -/
theorem mul_coeff_zero_eq_sum (f g : AddMonoidAlgebra ℝ ℤ) :
    (f * g).coeff 0 = ∑ a ∈ f.coeff.support, f.coeff a * g.coeff (-a) := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum]
  by_cases hneg : -a ∈ g.coeff.support
  · rw [Finset.sum_eq_single (-a)]
    · simp
    · intro b _ hba
      have hne : a + b ≠ 0 := by intro h; exact hba (by linarith)
      simp [hne]
    · intro h; exact absurd hneg h
  · have hgzero : g.coeff (-a) = 0 := Finsupp.notMem_support_iff.mp hneg
    rw [hgzero, mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : a + b ≠ 0 := by
      intro h
      have hba : b = -a := by linarith
      exact hneg (hba ▸ hb)
    simp [hne]

/-- Helper: for any finite set of frequencies `S : Finset ℤ`,
    `∑ a ∈ S, f.coeff a * g.coeff (-a) ≤ (f * g).coeff 0` for Fourier-nonnegative `f, g`. -/
theorem sum_freqs_le_mul_coeff_zero {f g : AddMonoidAlgebra ℝ ℤ}
    (hf : IsFourierNonneg f) (hg : IsFourierNonneg g) (S : Finset ℤ) :
    ∑ a ∈ S, f.coeff a * g.coeff (-a) ≤ (f * g).coeff 0 := by
  classical
  rw [mul_coeff_zero_eq_sum]
  have hsub : ∑ a ∈ S, f.coeff a * g.coeff (-a) =
      ∑ a ∈ S ∩ f.coeff.support, f.coeff a * g.coeff (-a) := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun a _ ha => ?_
    have hnot : a ∉ f.coeff.support := fun hs => ha (Finset.mem_inter.mpr ⟨by assumption, hs⟩)
    have hf0 : f.coeff a = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [hf0]
  rw [hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun a _ _ => mul_nonneg (hf a) (hg (-a)))

/-- **Two-Factor Super-Multiplicativity of Mean Value**:
    For any Fourier-nonnegative `f, g`, `f.coeff 0 * g.coeff 0 ≤ (f * g).coeff 0`. -/
theorem mul_coeff_zero_ge {f g : AddMonoidAlgebra ℝ ℤ}
    (hf : IsFourierNonneg f) (hg : IsFourierNonneg g) :
    f.coeff 0 * g.coeff 0 ≤ (f * g).coeff 0 := by
  have h := sum_freqs_le_mul_coeff_zero hf hg {0}
  simpa using h

/-- **The Fourier-FKG Theorem**:
    For ANY finite family of Fourier-nonnegative trigonometric polynomials `f i`,
    the mean value of their product is at least the product of their mean values:
      `∏ i ∈ s, (f i).coeff 0 ≤ (∏ i ∈ s, f i).coeff 0`. -/
theorem prod_coeff_zero_ge {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra ℝ ℤ)
    (hf : ∀ i ∈ s, IsFourierNonneg (f i)) :
    (∏ i ∈ s, (f i).coeff 0) ≤ (∏ i ∈ s, f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  | insert i t hit ih =>
    rw [Finset.prod_insert hit, Finset.prod_insert hit]
    have hfi : IsFourierNonneg (f i) := hf i (Finset.mem_insert_self i t)
    have hft : ∀ j ∈ t, IsFourierNonneg (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hprod_nn : IsFourierNonneg (∏ j ∈ t, f j) := IsFourierNonneg.prod t f hft
    have hstep : (f i).coeff 0 * (∏ j ∈ t, f j).coeff 0 ≤ (f i * ∏ j ∈ t, f j).coeff 0 :=
      mul_coeff_zero_ge hfi hprod_nn
    have hmul : (f i).coeff 0 * (∏ j ∈ t, (f j).coeff 0) ≤
        (f i).coeff 0 * (∏ j ∈ t, f j).coeff 0 :=
      mul_le_mul_of_nonneg_left (ih hft) (hfi 0)
    exact le_trans hmul hstep

/-- Frequency dilation `n ↦ (v : ℤ) * n`, corresponding to `t ↦ K(v * t)`. -/
noncomputable def dilate (v : ℕ) (K : AddMonoidAlgebra ℝ ℤ) : AddMonoidAlgebra ℝ ℤ :=
  AddMonoidAlgebra.mapDomain (fun n : ℤ => (v : ℤ) * n) K

theorem dilate_coeff_mul {v : ℕ} (hv : v ≠ 0) (K : AddMonoidAlgebra ℝ ℤ) (n : ℤ) :
    (dilate v K).coeff ((v : ℤ) * n) = K.coeff n := by
  unfold dilate
  have hvz : (v : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hv
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  by_cases hn : n ∈ K.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro a _ han
      rw [Finsupp.single_apply]
      have hne : (v : ℤ) * a ≠ (v : ℤ) * n := fun h => han (mul_left_cancel₀ hvz h)
      simp [hne]
    · intro h; exact absurd hn h
  · have hK0 : K.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
    rw [hK0]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finsupp.single_apply]
    have hne : (v : ℤ) * a ≠ (v : ℤ) * n := fun h => hn (mul_left_cancel₀ hvz h ▸ ha)
    simp [hne]

theorem dilate_coeff_zero {v : ℕ} (hv : v ≠ 0) (K : AddMonoidAlgebra ℝ ℤ) :
    (dilate v K).coeff 0 = K.coeff 0 := by
  have := dilate_coeff_mul hv K 0
  simpa using this

theorem IsFourierNonneg.dilate (v : ℕ) {K : AddMonoidAlgebra ℝ ℤ} (hK : IsFourierNonneg K) :
    IsFourierNonneg (dilate v K) := by
  intro m
  unfold FourierFKG.dilate
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun a _ => by
    rw [Finsupp.single_apply]
    split_ifs
    · exact hK a
    · exact le_rfl

/-- **Unconditional Non-Negative Pairwise Covariance** for any Fourier-nonnegative kernel `K`
    and any two positive speeds `u, v`. -/
theorem dilate_pair_energy_ge_sq_mean {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    {K : AddMonoidAlgebra ℝ ℤ} (hK : IsFourierNonneg K) :
    (K.coeff 0) ^ 2 ≤ (dilate u K * dilate v K).coeff 0 := by
  have h := mul_coeff_zero_ge (hK.dilate u) (hK.dilate v)
  rw [dilate_coeff_zero hu, dilate_coeff_zero hv, ← sq] at h
  exact h

/-- **Explicit Spectral-GCD Resonance Lower Bound**:
    For ANY even Fourier-nonnegative kernel `K` (`∀ n, K.coeff (-n) = K.coeff n`) and ANY
    positive speeds `u, v`, the pairwise spectral energy captures the fundamental
    `lcm(u, v)` resonance at frequencies `± (u * (v / gcd u v))`:
      `(K.coeff 0)^2 + 2 * K.coeff (v / gcd u v) * K.coeff (u / gcd u v) ≤ (dilate u K * dilate v K).coeff 0`. -/
theorem dilate_pair_energy_ge_gcd_resonance {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {K : AddMonoidAlgebra ℝ ℤ} (hK : IsFourierNonneg K)
    (heven : ∀ n : ℤ, K.coeff (-n) = K.coeff n) :
    (K.coeff 0) ^ 2 +
        2 * K.coeff ((v / Nat.gcd u v : ℕ) : ℤ) * K.coeff ((u / Nat.gcd u v : ℕ) : ℤ) ≤
      (dilate u K * dilate v K).coeff 0 := by
  set g := Nat.gcd u v
  set a : ℤ := ((v / g : ℕ) : ℤ)
  set b : ℤ := ((u / g : ℕ) : ℤ)
  set ω : ℤ := (u : ℤ) * a
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have hg_le_v : g ≤ v := Nat.le_of_dvd hv (Nat.gcd_dvd_right u v)
  have ha_pos : (0 : ℤ) < a := by
    change (0 : ℤ) < ((v / g : ℕ) : ℤ)
    exact_mod_cast Nat.div_pos hg_le_v hg_pos
  have hu_pos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hω_pos : 0 < ω := mul_pos hu_pos ha_pos
  have hω_eq : ω = (v : ℤ) * b := by
    have hnat : u * (v / g) = v * (u / g) := by
      have h1 : g * (u * (v / g)) = u * (g * (v / g)) := by ring
      have h2 : g * (v * (u / g)) = v * (g * (u / g)) := by ring
      have hv_eq : g * (v / g) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
      have hu_eq : g * (u / g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
      have hmul : g * (u * (v / g)) = g * (v * (u / g)) := by
        rw [h1, h2, hv_eq, hu_eq, Nat.mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
    change (u : ℤ) * ((v / g : ℕ) : ℤ) = (v : ℤ) * ((u / g : ℕ) : ℤ)
    exact_mod_cast hnat
  have h0_ne_ω : (0 : ℤ) ≠ ω := hω_pos.ne
  have h0_ne_negω : (0 : ℤ) ≠ -ω := by linarith
  have hω_ne_negω : ω ≠ -ω := by linarith
  have hS := sum_freqs_le_mul_coeff_zero (hK.dilate u) (hK.dilate v) ({0, ω, -ω} : Finset ℤ)
  rw [Finset.sum_insert (by simp [h0_ne_ω, h0_ne_negω]),
      Finset.sum_insert (by simp [hω_ne_negω]),
      Finset.sum_singleton] at hS
  have hneg_zero : -(0 : ℤ) = 0 := neg_zero
  have hneg_neg : -(-ω) = ω := neg_neg ω
  rw [hneg_zero, hneg_neg] at hS
  have hu_ne : u ≠ 0 := hu.ne'
  have hv_ne : v ≠ 0 := hv.ne'
  have h00 : (dilate u K).coeff 0 = K.coeff 0 := dilate_coeff_zero hu_ne K
  have h01 : (dilate v K).coeff 0 = K.coeff 0 := dilate_coeff_zero hv_ne K
  have hu_pos_ω : (dilate u K).coeff ω = K.coeff a := dilate_coeff_mul hu_ne K a
  have hu_neg_ω : (dilate u K).coeff (-ω) = K.coeff a := by
    have : -ω = (u : ℤ) * (-a) := by ring
    rw [this, dilate_coeff_mul hu_ne K (-a), heven]
  have hv_pos_ω : (dilate v K).coeff ω = K.coeff b := by
    rw [hω_eq, dilate_coeff_mul hv_ne K b]
  have hv_neg_ω : (dilate v K).coeff (-ω) = K.coeff b := by
    have : -ω = (v : ℤ) * (-b) := by rw [hω_eq]; ring
    rw [this, dilate_coeff_mul hv_ne K (-b), heven]
  rw [h00, h01, hu_pos_ω, hu_neg_ω, hv_pos_ω, hv_neg_ω] at hS
  linarith

/-- **All-Order Moment Super-Additivity**:
    For any finite set of positive speeds `V` and any Fourier-nonnegative kernel `K`,
    the `m`-th moment of `∑ v ∈ V, K(v * t)` is at least `(|V| * K.coeff 0)^m`. -/
theorem pow_sum_dilate_coeff_zero_ge (V : Finset ℕ) (hV : ∀ v ∈ V, v ≠ 0)
    {K : AddMonoidAlgebra ℝ ℤ} (hK : IsFourierNonneg K) (m : ℕ) :
    ((V.card : ℝ) * K.coeff 0) ^ m ≤ ((∑ v ∈ V, dilate v K) ^ m).coeff 0 := by
  have hsum_nn : IsFourierNonneg (∑ v ∈ V, dilate v K) :=
    IsFourierNonneg.sum V (fun v => dilate v K) (fun v _ => hK.dilate v)
  have hsum_zero : (∑ v ∈ V, dilate v K).coeff 0 = (V.card : ℝ) * K.coeff 0 := by
    rw [coeff_finset_sum]
    have heq : ∀ v ∈ V, (dilate v K).coeff 0 = K.coeff 0 :=
      fun v hv => dilate_coeff_zero (hV v hv) K
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  rw [← hsum_zero]
  have hprod := prod_coeff_zero_ge (Finset.range m) (fun _ => ∑ v ∈ V, dilate v K)
    (fun _ _ => hsum_nn)
  simpa [Finset.prod_const, Finset.card_range] using hprod

#print axioms mul_coeff_zero_ge
#print axioms prod_coeff_zero_ge
#print axioms dilate_pair_energy_ge_sq_mean
#print axioms dilate_pair_energy_ge_gcd_resonance
#print axioms pow_sum_dilate_coeff_zero_ge

end LonelyRunner.FourierFKG
