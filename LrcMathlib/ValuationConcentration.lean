import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Valuation Concentration & Large GCD Estimates (Hu & Jing §6 / Green–Walker)

Verified in Mathlib4 `v4.36.0`, zero `sorry`, standard axioms only.

Main results (using Mathlib4's canonical `p`-adic valuation `n.factorization p = v_p(n)`):
1. `pow_min_factorization_dvd_gcd`: for any `p, u, v : ℕ`,
   `p ^ min (u.factorization p) (v.factorization p) ∣ Nat.gcd u v`.
2. `prod_pow_min_factorization_dvd_gcd`: for any finite set of primes `P` and any `u, v : ℕ`,
   `∏ p ∈ P, p ^ min (u.factorization p) (v.factorization p) ∣ Nat.gcd u v`,
   yielding `∏ p ∈ P, p ^ min (u.factorization p) (v.factorization p) ≤ Nat.gcd u v` for `u > 0`.
3. `valuation_bucket_cauchy_schwarz`: if a finite set `V` is partitioned into valuation
   buckets indexed by `E` (`∀ v ∈ V, f v ∈ E`), then the number of colliding pairs
   `∑ e ∈ E, (V.filter (fun v => f v = e)).card ^ 2` satisfies
   `(V.card : ℝ) ^ 2 ≤ (E.card : ℝ) * ∑ e ∈ E, ((V.filter (fun v => f v = e)).card : ℝ) ^ 2`.
-/

namespace LonelyRunner.ValuationConcentration

/-- For any `p, u, v : ℕ`, `p ^ min (v_p(u)) (v_p(v))` divides `gcd u v`. -/
theorem pow_min_factorization_dvd_gcd (p u v : ℕ) :
    p ^ min (u.factorization p) (v.factorization p) ∣ Nat.gcd u v := by
  have hdu : p ^ min (u.factorization p) (v.factorization p) ∣ u :=
    dvd_trans (Nat.pow_dvd_pow p (min_le_left _ _)) (Nat.ordProj_dvd u p)
  have hdv : p ^ min (u.factorization p) (v.factorization p) ∣ v :=
    dvd_trans (Nat.pow_dvd_pow p (min_le_right _ _)) (Nat.ordProj_dvd v p)
  exact Nat.dvd_gcd hdu hdv

/-- Distinct prime powers are pairwise coprime. -/
theorem coprime_prime_pows {p q a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr hne).pow a b

/-- Helper: if `m` is coprime to every `f q` for `q ∈ s`, then `m` is coprime to `∏ q ∈ s, f q`. -/
theorem coprime_finset_prod {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℕ)
    (h : ∀ q ∈ s, Nat.Coprime m (f q)) :
    Nat.Coprime m (∏ q ∈ s, f q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert q t hqt ih =>
    rw [Finset.prod_insert hqt]
    exact (h q (Finset.mem_insert_self q t)).mul_right
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

/-- For any finite set of primes `P` and any `u, v : ℕ`, the product of common prime
    powers divides `gcd u v`. -/
theorem prod_pow_min_factorization_dvd_gcd (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (u v : ℕ) :
    (∏ p ∈ P, p ^ min (u.factorization p) (v.factorization p)) ∣ Nat.gcd u v := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ min (u.factorization p) (v.factorization p))
        (∏ q ∈ s, q ^ min (u.factorization q) (v.factorization q)) := by
      refine coprime_finset_prod s _ _ fun q hq => ?_
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact coprime_prime_pows hp (hs q hq) hne
    exact hcop.mul_dvd_of_dvd_of_dvd (pow_min_factorization_dvd_gcd p u v) (ih hs)

/-- Concrete GCD lower bound from shared prime valuations across any finite prime set `P`. -/
theorem gcd_ge_prod_min_factorization (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {u v : ℕ} (hu : 0 < u) :
    (∏ p ∈ P, p ^ min (u.factorization p) (v.factorization p)) ≤ Nat.gcd u v := by
  have hdvd := prod_pow_min_factorization_dvd_gcd P hP u v
  have hpos : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left v hu
  exact Nat.le_of_dvd hpos hdvd

/-- **Green–Walker Valuation Bucket Collision Lower Bound (Cauchy–Schwarz)**:
    If `f : ℕ → ℕ` (e.g. `fun v => v.factorization p`) maps every `v ∈ V` into a finite set of
    valuation levels `E`, then the sum of squared bucket sizes satisfies
    `|V|^2 ≤ |E| * ∑_{e ∈ E} |V_e|^2`. -/
theorem valuation_bucket_cauchy_schwarz (V E : Finset ℕ) (f : ℕ → ℕ)
    (hmap : ∀ v ∈ V, f v ∈ E) :
    ((V.card : ℝ) ^ 2) ≤
      (E.card : ℝ) * ∑ e ∈ E, ((V.filter (fun v => f v = e)).card : ℝ) ^ 2 := by
  have hpart : (V.card : ℝ) = ∑ e ∈ E, ((V.filter (fun v => f v = e)).card : ℝ) := by
    have hnat : V.card = ∑ e ∈ E, (V.filter (fun v => f v = e)).card :=
      Finset.card_eq_sum_card_fiberwise (s := V) (t := E) (f := f) hmap
    exact_mod_cast hnat
  rw [hpart]
  have h := sq_sum_le_card_mul_sum_sq (s := E)
    (f := fun e => ((V.filter (fun v => f v = e)).card : ℝ))
  simpa [nsmul_eq_mul] using h

#print axioms pow_min_factorization_dvd_gcd
#print axioms prod_pow_min_factorization_dvd_gcd
#print axioms gcd_ge_prod_min_factorization
#print axioms valuation_bucket_cauchy_schwarz

end LonelyRunner.ValuationConcentration
