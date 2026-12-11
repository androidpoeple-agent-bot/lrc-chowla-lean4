import LrcMathlib.FourierFKG
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Anti-Fejér Origin-Annihilator (`OriginExcisor.lean`)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

A companion algebraic-harmonic tool to `FourierFKG.lean` designed specifically to strip out
the trivial `t = 0` starting-gun spike without introducing unbounded rebound weights:

For any integer `Q ≥ 2`, define the Anti-Fejér polynomial `antiFejer Q : AddMonoidAlgebra ℝ ℤ`
representing `U_Q(t) = (Q - F_Q(t)) / (Q - 1) ∈ [0, Q/(Q-1)]`:
- `coeff 0 = 1` (exact probability density: `∫ U_Q = 1`),
- `coeff q = -(1 - |q|/Q) / (Q - 1)` for `1 ≤ |q| < Q`,
- `coeff q = 0` for `|q| ≥ Q`.

Main theorems:
1. `antiFejer_coeff_zero`: `(antiFejer Q).coeff 0 = 1`.
2. `antiFejer_coeff_of_abs_ge`: for `Q ≤ |q|`, `(antiFejer Q).coeff q = 0`.
3. `antiFejer_preserves_mean_of_high_freq`: if every nonzero frequency `n` with `F.coeff n ≠ 0`
   satisfies `Q ≤ |n|` (in particular `F = ∑ v ∈ V, dilate v K` when `∀ v ∈ V, Q ≤ v`), then
     `(antiFejer Q * F).coeff 0 = F.coeff 0` (EXACT zero loss on the mean!).
4. `antiFejer_preserves_dilate_mean`: for any speed `v ≥ Q` and any kernel `K`,
     `(antiFejer Q * dilate v K).coeff 0 = K.coeff 0`.
5. `antiFejer_mul_fourierNonneg_ge`: for ANY Fourier-nonnegative `F` (e.g. `S^2` or `∏ f_i`),
     `F.coeff 0 - (1 / (Q - 1)) * ∑ q ∈ lowFreqBand Q, F.coeff (-q) ≤ (antiFejer Q * F).coeff 0`,
   showing that stripping the `t = 0` spike only subtracts `1/(Q-1)` of the low-frequency band.
-/

namespace LonelyRunner.OriginExcisor

open AddMonoidAlgebra LonelyRunner.FourierFKG

/-- The symmetric integer band `(-Q, Q) \ {0}` of nonzero low frequencies. -/
def lowFreqBand (Q : ℕ) : Finset ℤ :=
  ((Finset.range Q).erase 0).image (fun k : ℕ => (k : ℤ)) ∪
    ((Finset.range Q).erase 0).image (fun k : ℕ => -(k : ℤ))

theorem mem_lowFreqBand_iff {Q : ℕ} {q : ℤ} :
    q ∈ lowFreqBand Q ↔ q ≠ 0 ∧ |q| < (Q : ℤ) := by
  unfold lowFreqBand
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_range]
  constructor
  · rintro (⟨k, ⟨hk0, hkQ⟩, rfl⟩ | ⟨k, ⟨hk0, hkQ⟩, rfl⟩)
    · refine ⟨Int.natCast_ne_zero.mpr hk0, ?_⟩
      rw [abs_of_nonneg (Int.natCast_nonneg k)]
      exact_mod_cast hkQ
    · refine ⟨neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hk0), ?_⟩
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg k)]
      exact_mod_cast hkQ
  · rintro ⟨hq0, hqQ⟩
    rcases le_or_gt 0 q with hpos | hneg
    · left
      refine ⟨q.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hpos⟩
      · intro h
        have : q = 0 := by
          have h1 := Int.toNat_of_nonneg hpos
          rw [h] at h1
          exact h1.symm
        exact hq0 this
      · have h1 : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hpos
        rw [abs_of_nonneg hpos] at hqQ
        omega
    · right
      have hpos' : 0 ≤ -q := by omega
      refine ⟨(-q).toNat, ⟨?_, ?_⟩, ?_⟩
      · intro h
        have : -q = 0 := by
          have h1 := Int.toNat_of_nonneg hpos'
          rw [h] at h1
          exact h1.symm
        omega
      · have h1 : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg hpos'
        rw [abs_of_neg hneg] at hqQ
        omega
      · rw [Int.toNat_of_nonneg hpos', neg_neg]

theorem zero_notMem_lowFreqBand (Q : ℕ) : (0 : ℤ) ∉ lowFreqBand Q := by
  rw [mem_lowFreqBand_iff]
  simp

/-- The Anti-Fejér origin-annihilating kernel `U_Q` in `AddMonoidAlgebra ℝ ℤ` for `Q ≥ 2`:
    `U_Q = 1 - ∑_{0 < |q| < Q} ((1 - |q|/Q) / (Q - 1)) · e_q`. -/
noncomputable def antiFejer (Q : ℕ) : AddMonoidAlgebra ℝ ℤ :=
  (1 : AddMonoidAlgebra ℝ ℤ) -
    ∑ q ∈ lowFreqBand Q,
      AddMonoidAlgebra.single q ((1 - ((|q| : ℤ) : ℝ) / (Q : ℝ)) / ((Q : ℝ) - 1))

theorem coeff_antiFejer (Q : ℕ) (n : ℤ) :
    (antiFejer Q).coeff n =
      (if n = 0 then (1 : ℝ) else 0) -
        if n ∈ lowFreqBand Q then (1 - ((|n| : ℤ) : ℝ) / (Q : ℝ)) / ((Q : ℝ) - 1) else 0 := by
  unfold antiFejer
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_finset_sum]
  have h1 : (if (0 : ℤ) = n then (1 : ℝ) else 0) = (if n = 0 then 1 else 0) := by
    by_cases h : n = 0 <;> simp [h, eq_comm]
  rw [h1]
  congr 1
  by_cases hn : n ∈ lowFreqBand Q
  · rw [if_pos hn, Finset.sum_eq_single n]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro q _ hqn
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hqn]
    · intro h; exact absurd hn h
  · rw [if_neg hn]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqn : q ≠ n := fun h => hn (h ▸ hq)
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hqn]

/-- Exact unit mass: `(antiFejer Q).coeff 0 = 1`. -/
theorem antiFejer_coeff_zero (Q : ℕ) : (antiFejer Q).coeff 0 = 1 := by
  rw [coeff_antiFejer]
  simp [zero_notMem_lowFreqBand Q]

/-- Strict band-limit: `(antiFejer Q).coeff n = 0` for all `|n| ≥ Q` (and `n ≠ 0`). -/
theorem antiFejer_coeff_of_abs_ge {Q : ℕ} {n : ℤ} (hn0 : n ≠ 0) (hge : (Q : ℤ) ≤ |n|) :
    (antiFejer Q).coeff n = 0 := by
  rw [coeff_antiFejer, if_neg hn0]
  have hnot : n ∉ lowFreqBand Q := by
    rw [mem_lowFreqBand_iff]
    intro h
    linarith [h.2]
  simp [hnot]

/-- Support of `antiFejer Q` is contained in `insert 0 (lowFreqBand Q)`. -/
theorem antiFejer_support_subset (Q : ℕ) :
    (antiFejer Q).coeff.support ⊆ insert 0 (lowFreqBand Q) := by
  intro n hn
  rw [Finsupp.mem_support_iff] at hn
  by_cases h0 : n = 0
  · subst h0; exact Finset.mem_insert_self 0 _
  · refine Finset.mem_insert_of_mem ?_
    by_contra hnot
    have hzero : (antiFejer Q).coeff n = 0 := by
      rw [coeff_antiFejer, if_neg h0, if_neg hnot]; ring
    exact hn hzero

/-- Exact convolution formula for `(antiFejer Q * F).coeff 0`:
    equals `F.coeff 0 - ∑_{q ∈ lowFreqBand Q} ((1 - |q|/Q)/(Q-1)) * F.coeff (-q)`. -/
theorem antiFejer_mul_coeff_zero (Q : ℕ) (F : AddMonoidAlgebra ℝ ℤ) :
    (antiFejer Q * F).coeff 0 =
      F.coeff 0 -
        ∑ q ∈ lowFreqBand Q,
          ((1 - ((|q| : ℤ) : ℝ) / (Q : ℝ)) / ((Q : ℝ) - 1)) * F.coeff (-q) := by
  rw [mul_coeff_zero_eq_sum]
  have hsub : ∑ a ∈ (antiFejer Q).coeff.support, (antiFejer Q).coeff a * F.coeff (-a) =
      ∑ a ∈ insert 0 (lowFreqBand Q), (antiFejer Q).coeff a * F.coeff (-a) := by
    refine Finset.sum_subset (antiFejer_support_subset Q) fun a _ ha => ?_
    have h0 : (antiFejer Q).coeff a = 0 := Finsupp.notMem_support_iff.mp ha
    simp [h0]
  rw [hsub, Finset.sum_insert (zero_notMem_lowFreqBand Q), antiFejer_coeff_zero, one_mul, neg_zero]
  have hband : ∑ q ∈ lowFreqBand Q, (antiFejer Q).coeff q * F.coeff (-q) =
      - ∑ q ∈ lowFreqBand Q,
          ((1 - ((|q| : ℤ) : ℝ) / (Q : ℝ)) / ((Q : ℝ) - 1)) * F.coeff (-q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : q ≠ 0 := (mem_lowFreqBand_iff.mp hq).1
    rw [coeff_antiFejer, if_neg hq0, if_pos hq]
    ring
  rw [hband]
  ring

/-- **Zero-Loss Mean Preservation Theorem**:
    If `F` has no nonzero frequencies in the low band `(-Q, Q) \ {0}`, then multiplying by
    the Anti-Fejér origin-annihilator `U_Q` preserves the mean value EXACTLY. -/
theorem antiFejer_preserves_mean_of_high_freq {Q : ℕ} {F : AddMonoidAlgebra ℝ ℤ}
    (hhigh : ∀ n : ℤ, n ≠ 0 → |n| < (Q : ℤ) → F.coeff n = 0) :
    (antiFejer Q * F).coeff 0 = F.coeff 0 := by
  rw [antiFejer_mul_coeff_zero]
  have hzero : ∑ q ∈ lowFreqBand Q,
      ((1 - ((|q| : ℤ) : ℝ) / (Q : ℝ)) / ((Q : ℝ) - 1)) * F.coeff (-q) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have ⟨hq0, hqQ⟩ := mem_lowFreqBand_iff.mp hq
    have hlt : |-q| < (Q : ℤ) := by rw [abs_neg]; exact hqQ
    have hneg0 : -q ≠ 0 := neg_ne_zero.mpr hq0
    rw [hhigh (-q) hneg0 hlt, mul_zero]
  rw [hzero, sub_zero]

/-- **Zero-Loss Mean Preservation for Dilated Kernels**:
    For any speed `v ≥ Q` (`Q ≥ 1`) and any kernel `K`, `U_Q` preserves `K(v * t)`'s mean EXACTLY. -/
theorem antiFejer_preserves_dilate_mean {Q v : ℕ} (hQ : 1 ≤ Q) (hv : Q ≤ v)
    (K : AddMonoidAlgebra ℝ ℤ) :
    (antiFejer Q * dilate v K).coeff 0 = K.coeff 0 := by
  have hv_ne : v ≠ 0 := by omega
  rw [← dilate_coeff_zero hv_ne K]
  refine antiFejer_preserves_mean_of_high_freq fun n hn0 hlt => ?_
  unfold dilate
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finsupp.single_apply]
  have hne : (v : ℤ) * a ≠ n := by
    intro heq
    by_cases ha : a = 0
    · subst ha; simp at heq; exact hn0 heq.symm
    · have h1 : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
      have hv_ge : (Q : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv
      have habs : (v : ℤ) * 1 ≤ |(v : ℤ) * a| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (v : ℤ))]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [heq] at habs
      linarith
  simp [hne]

/-- **Origin-Excised Spectral Energy Lower Bound**:
    For any `Q ≥ 2` and any Fourier-nonnegative `F` (e.g. `S^2` or `∏ f_i`), stripping the
    `t = 0` spike via `U_Q` loses at most `1/(Q - 1)` of the low-frequency band `0 < |q| < Q`. -/
theorem antiFejer_mul_fourierNonneg_ge {Q : ℕ} (hQ : 2 ≤ Q)
    {F : AddMonoidAlgebra ℝ ℤ} (hF : IsFourierNonneg F) :
    F.coeff 0 - (1 / ((Q : ℝ) - 1)) * ∑ q ∈ lowFreqBand Q, F.coeff (-q) ≤
      (antiFejer Q * F).coeff 0 := by
  rw [antiFejer_mul_coeff_zero, Finset.mul_sum]
  have hQ1 : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  have hsum : ∑ q ∈ lowFreqBand Q,
      ((1 - ((|q| : ℤ) : ℝ) / (Q : ℝ)) / ((Q : ℝ) - 1)) * F.coeff (-q) ≤
      ∑ q ∈ lowFreqBand Q, (1 / ((Q : ℝ) - 1)) * F.coeff (-q) := by
    refine Finset.sum_le_sum fun q _ => ?_
    have hcoeff : ((1 - ((|q| : ℤ) : ℝ) / (Q : ℝ)) / ((Q : ℝ) - 1)) ≤ 1 / ((Q : ℝ) - 1) := by
      apply div_le_div_of_nonneg_right _ hQ1.le
      have habs : (0 : ℝ) ≤ ((|q| : ℤ) : ℝ) / (Q : ℝ) := by
        apply div_nonneg
        · exact_mod_cast abs_nonneg q
        · exact hQ0.le
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (hF (-q))
  linarith

#print axioms antiFejer_coeff_zero
#print axioms antiFejer_preserves_mean_of_high_freq
#print axioms antiFejer_preserves_dilate_mean
#print axioms antiFejer_mul_fourierNonneg_ge

end LonelyRunner.OriginExcisor
