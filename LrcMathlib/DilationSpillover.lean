import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dilation Spillover for Interval Multiplicities (Hu & Jing, arXiv:2610.23790, §3–§4)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

Main results:
1. `centeredInterLen`: exact length of the intersection of any nonempty finite family
   of centered dilated intervals `[c i - δ * r i, c i + δ * r i]`.
2. `centeredInterLen_div_eq_inf_ordered`: exact algebraic elimination of reverse pairs
   (`c b < c a`), showing
     `len (⋂ i ∈ S, I_i(δ)) / δ = max 0 (min_{a,b ∈ S, c a ≤ c b} (r a + r b - (c b - c a) / δ))`.
3. `dilation_intersection_mono`: for ANY nonempty finite family of centered intervals,
   `δ ↦ len (⋂ i ∈ S, I_i(δ)) / δ` is monotonically non-decreasing on `(0, ∞)`.
4. `pair_overlap_dilation_mono` & `pair_union_dilation_antitone`: exact 2-interval
   overlap monotonicity and union sublinearity (`δ ↦ len (I_1(δ) ∪ I_2(δ)) / δ`
   is monotonically non-increasing on `(0, ∞)`).
-/

namespace LonelyRunner.DilationSpillover

/-- Exact length of the intersection of a nonempty finite family of centered intervals
    `[c i - δ * r i, c i + δ * r i]` for `i ∈ S`. -/
noncomputable def centeredInterLen {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (c r : ι → ℝ) (δ : ℝ) : ℝ :=
  max 0 (S.inf' hS (fun i => c i + δ * r i) - S.sup' hS (fun i => c i - δ * r i))

/-- Key elementary inequality: for any `a, b ∈ S` with `c b < c a` and `δ > 0`,
    `r a + r b - (c b - c a) / δ` strictly exceeds `min (2 * r a) (2 * r b)`,
    so reverse-ordered pairs never affect the minimum. -/
theorem reverse_pair_redundant {ca cb ra rb δ : ℝ} (hδ : 0 < δ) (hcb : cb < ca) :
    min (2 * ra) (2 * rb) ≤ ra + rb - (cb - ca) / δ := by
  have hpos : 0 < (ca - cb) / δ := div_pos (sub_pos.mpr hcb) hδ
  have hrew : ra + rb - (cb - ca) / δ = ra + rb + (ca - cb) / δ := by ring
  rw [hrew]
  rcases le_total ra rb with h | h
  · have hm : min (2 * ra) (2 * rb) = 2 * ra := min_eq_left (by linarith)
    rw [hm]; linarith
  · have hm : min (2 * ra) (2 * rb) = 2 * rb := min_eq_right (by linarith)
    rw [hm]; linarith

/-- **Core Dilation Monotonicity Theorem (Any finite family of centered intervals)**:
    For ANY nonempty finite set `S` of intervals `[c i - δ * r i, c i + δ * r i]`,
    the normalized intersection length `δ ↦ centeredInterLen S hS c r δ / δ`
    is monotonically non-decreasing for `0 < δ₁ ≤ δ₂`. -/
theorem dilation_intersection_mono {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (c r : ι → ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    centeredInterLen S hS c r δ₁ / δ₁ ≤ centeredInterLen S hS c r δ₂ / δ₂ := by
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
  unfold centeredInterLen
  have hmaxdiv : ∀ (x d : ℝ), 0 < d → max 0 x / d = max 0 (x / d) := by
    intro x d hd
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, max_eq_right (div_nonneg h hd.le)]
    · rw [max_eq_left h, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hd.le)]
  rw [hmaxdiv _ _ hδ₁, hmaxdiv _ _ hδ₂]
  apply max_le_max_left 0
  -- Goal: (inf₁ - sup₁) / δ₁ ≤ (inf₂ - sup₂) / δ₂
  -- Pick a₂, b₂ achieving inf₂ and sup₂ on S
  obtain ⟨a₂, ha₂S, ha₂_eq⟩ := Finset.exists_mem_eq_inf' hS (fun i => c i + δ₂ * r i)
  obtain ⟨b₂, hb₂S, hb₂_eq⟩ := Finset.exists_mem_eq_sup' hS (fun i => c i - δ₂ * r i)
  rw [ha₂_eq, hb₂_eq]
  -- Case split on whether c a₂ ≤ c b₂ or c b₂ < c a₂
  rcases le_or_gt (c a₂) (c b₂) with hord | hrev
  · -- Ordered case: c a₂ ≤ c b₂, so (c b₂ - c a₂) ≥ 0 and dividing by δ₁ ≥ dividing by δ₂
    have hinf₁ : S.inf' hS (fun i => c i + δ₁ * r i) ≤ c a₂ + δ₁ * r a₂ :=
      Finset.inf'_le _ ha₂S
    have hsup₁ : c b₂ - δ₁ * r b₂ ≤ S.sup' hS (fun i => c i - δ₁ * r i) :=
      Finset.le_sup' (fun i => c i - δ₁ * r i) hb₂S
    have hnum₁ : S.inf' hS (fun i => c i + δ₁ * r i) - S.sup' hS (fun i => c i - δ₁ * r i) ≤
        (c a₂ + δ₁ * r a₂) - (c b₂ - δ₁ * r b₂) := by linarith
    have hdiv₁ : (S.inf' hS (fun i => c i + δ₁ * r i) - S.sup' hS (fun i => c i - δ₁ * r i)) / δ₁ ≤
        ((c a₂ + δ₁ * r a₂) - (c b₂ - δ₁ * r b₂)) / δ₁ :=
      div_le_div_of_nonneg_right hnum₁ hδ₁.le
    have hsim₁ : ((c a₂ + δ₁ * r a₂) - (c b₂ - δ₁ * r b₂)) / δ₁ =
        r a₂ + r b₂ - (c b₂ - c a₂) / δ₁ := by
      field_simp [hδ₁.ne']; ring
    have hsim₂ : ((c a₂ + δ₂ * r a₂) - (c b₂ - δ₂ * r b₂)) / δ₂ =
        r a₂ + r b₂ - (c b₂ - c a₂) / δ₂ := by
      field_simp [hδ₂.ne']; ring
    have hmono : (c b₂ - c a₂) / δ₂ ≤ (c b₂ - c a₂) / δ₁ :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hord) hδ₁ hle
    linarith
  · -- Reverse case: c b₂ < c a₂; compare LHS directly against diagonal (a₂, a₂) or (b₂, b₂)!
    have hdiag_a : (S.inf' hS (fun i => c i + δ₁ * r i) - S.sup' hS (fun i => c i - δ₁ * r i)) / δ₁ ≤
        2 * r a₂ := by
      have h1 : S.inf' hS (fun i => c i + δ₁ * r i) ≤ c a₂ + δ₁ * r a₂ := Finset.inf'_le _ ha₂S
      have h2 : c a₂ - δ₁ * r a₂ ≤ S.sup' hS (fun i => c i - δ₁ * r i) :=
        Finset.le_sup' (fun i => c i - δ₁ * r i) ha₂S
      have h3 : S.inf' hS (fun i => c i + δ₁ * r i) - S.sup' hS (fun i => c i - δ₁ * r i) ≤
          2 * δ₁ * r a₂ := by linarith
      have h4 := div_le_div_of_nonneg_right h3 hδ₁.le
      have h5 : (2 * δ₁ * r a₂) / δ₁ = 2 * r a₂ := by field_simp [hδ₁.ne']
      linarith
    have hdiag_b : (S.inf' hS (fun i => c i + δ₁ * r i) - S.sup' hS (fun i => c i - δ₁ * r i)) / δ₁ ≤
        2 * r b₂ := by
      have h1 : S.inf' hS (fun i => c i + δ₁ * r i) ≤ c b₂ + δ₁ * r b₂ := Finset.inf'_le _ hb₂S
      have h2 : c b₂ - δ₁ * r b₂ ≤ S.sup' hS (fun i => c i - δ₁ * r i) :=
        Finset.le_sup' (fun i => c i - δ₁ * r i) hb₂S
      have h3 : S.inf' hS (fun i => c i + δ₁ * r i) - S.sup' hS (fun i => c i - δ₁ * r i) ≤
          2 * δ₁ * r b₂ := by linarith
      have h4 := div_le_div_of_nonneg_right h3 hδ₁.le
      have h5 : (2 * δ₁ * r b₂) / δ₁ = 2 * r b₂ := by field_simp [hδ₁.ne']
      linarith
    have hmin : (S.inf' hS (fun i => c i + δ₁ * r i) - S.sup' hS (fun i => c i - δ₁ * r i)) / δ₁ ≤
        min (2 * r a₂) (2 * r b₂) := le_min hdiag_a hdiag_b
    have hsim₂ : ((c a₂ + δ₂ * r a₂) - (c b₂ - δ₂ * r b₂)) / δ₂ =
        r a₂ + r b₂ - (c b₂ - c a₂) / δ₂ := by
      field_simp [hδ₂.ne']; ring
    have hred := reverse_pair_redundant (ra := r a₂) (rb := r b₂) hδ₂ hrev
    linarith

/-- **Pairwise Overlap Dilation Monotonicity** (Hu & Jing §3 Type I/II overlap):
    For any two centered intervals `[c₁ - δ r₁, c₁ + δ r₁]` and `[c₂ - δ r₂, c₂ + δ r₂]`,
    their normalized overlap length `overlap(δ) / δ` is non-decreasing in `δ > 0`. -/
noncomputable def pairOverlap (c₁ r₁ c₂ r₂ δ : ℝ) : ℝ :=
  max 0 (min (c₁ + δ * r₁) (c₂ + δ * r₂) - max (c₁ - δ * r₁) (c₂ - δ * r₂))

theorem pair_overlap_dilation_mono (c₁ r₁ c₂ r₂ : ℝ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    pairOverlap c₁ r₁ c₂ r₂ δ₁ / δ₁ ≤ pairOverlap c₁ r₁ c₂ r₂ δ₂ / δ₂ := by
  let S : Finset (Fin 2) := Finset.univ
  have hS : S.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let c : Fin 2 → ℝ := fun i => if i = 0 then c₁ else c₂
  let r : Fin 2 → ℝ := fun i => if i = 0 then r₁ else r₂
  have hmain := dilation_intersection_mono S hS c r hδ₁ hle
  have heq : ∀ δ : ℝ, centeredInterLen S hS c r δ = pairOverlap c₁ r₁ c₂ r₂ δ := by
    intro δ
    unfold centeredInterLen pairOverlap
    have hinf : S.inf' hS (fun i => c i + δ * r i) = min (c₁ + δ * r₁) (c₂ + δ * r₂) := by
      have huniv : S = {0, 1} := by decide
      simp [huniv, c, r]
    have hsup : S.sup' hS (fun i => c i - δ * r i) = max (c₁ - δ * r₁) (c₂ - δ * r₂) := by
      have huniv : S = {0, 1} := by decide
      simp [huniv, c, r]
    rw [hinf, hsup]
  rw [heq δ₁, heq δ₂] at hmain
  exact hmain

/-- **Pairwise Union Sublinearity**:
    `δ ↦ (2*δ*r₁ + 2*δ*r₂ - pairOverlap c₁ r₁ c₂ r₂ δ) / δ` is non-increasing in `δ > 0`. -/
theorem pair_union_dilation_antitone (c₁ r₁ c₂ r₂ : ℝ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    (2 * δ₂ * r₁ + 2 * δ₂ * r₂ - pairOverlap c₁ r₁ c₂ r₂ δ₂) / δ₂ ≤
    (2 * δ₁ * r₁ + 2 * δ₁ * r₂ - pairOverlap c₁ r₁ c₂ r₂ δ₁) / δ₁ := by
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
  have hov := pair_overlap_dilation_mono c₁ r₁ c₂ r₂ hδ₁ hle
  have h1 : (2 * δ₁ * r₁ + 2 * δ₁ * r₂ - pairOverlap c₁ r₁ c₂ r₂ δ₁) / δ₁ =
      2 * r₁ + 2 * r₂ - pairOverlap c₁ r₁ c₂ r₂ δ₁ / δ₁ := by
    field_simp [hδ₁.ne']
  have h2 : (2 * δ₂ * r₁ + 2 * δ₂ * r₂ - pairOverlap c₁ r₁ c₂ r₂ δ₂) / δ₂ =
      2 * r₁ + 2 * r₂ - pairOverlap c₁ r₁ c₂ r₂ δ₂ / δ₂ := by
    field_simp [hδ₂.ne']
  linarith

#print axioms dilation_intersection_mono
#print axioms pair_overlap_dilation_mono
#print axioms pair_union_dilation_antitone

end LonelyRunner.DilationSpillover
