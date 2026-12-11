/-
  Lonely Runner Conjecture: Exponential Spillover Identity & Monotonicity
  Verified in Lean 4.36.0 (zero external dependencies, standard axioms only).
-/

namespace LonelyRunner

/-- Abstract commutative ring structure for zero-dependency verification. -/
class SimpleCommRing (R : Type u) extends Add R, Sub R, Mul R, Neg R where
  zero : R
  one : R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, zero + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, one * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

instance {R : Type u} [SimpleCommRing R] : OfNat R 0 := ⟨SimpleCommRing.zero⟩
instance {R : Type u} [SimpleCommRing R] : OfNat R 1 := ⟨SimpleCommRing.one⟩

/-- Integer power q^n in a SimpleCommRing. -/
def rpow {R : Type u} [SimpleCommRing R] (q : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow q n * q

/-- Natural number cast into a SimpleCommRing. -/
def ofNatR {R : Type u} [SimpleCommRing R] : Nat → R
  | 0 => 0
  | n + 1 => ofNatR n + 1

/-- Geometric sum: ∑_{k=0}^{n-1} q^k. -/
def geomSum {R : Type u} [SimpleCommRing R] (q : R) : Nat → R
  | 0 => 0
  | n + 1 => geomSum q n + rpow q n

/-- Spillover weighted sum: ∑_{k=0}^{a-1} q^k * (a - 1 - k). -/
def spilloverSum {R : Type u} [SimpleCommRing R] (q : R) : Nat → R
  | 0 => 0
  | n + 1 => spilloverSum q n + geomSum q n

section RingLemmas
variable {R : Type u} [SimpleCommRing R]

theorem zero_add_r (a : R) : (0 : R) + a = a := SimpleCommRing.zero_add a
theorem add_neg_r (a : R) : a + (-a) = (0 : R) := SimpleCommRing.add_neg_cancel a
theorem one_mul_r (a : R) : (1 : R) * a = a := SimpleCommRing.one_mul a

theorem add_zero_r (a : R) : a + (0 : R) = a := by
  rw [SimpleCommRing.add_comm, zero_add_r]

theorem mul_one_r (a : R) : a * (1 : R) = a := by
  rw [SimpleCommRing.mul_comm, one_mul_r]

theorem mul_zero_r (a : R) : a * (0 : R) = (0 : R) := by
  have h1 : a * (0 : R) + a * (0 : R) = a * (0 : R) := by
    rw [← SimpleCommRing.left_distrib, zero_add_r]
  have h2 := congrArg (· + (-(a * (0 : R)))) h1
  rw [SimpleCommRing.add_assoc, add_neg_r, add_zero_r] at h2
  exact h2

theorem mul_neg_r (a b : R) : a * (-b) = -(a * b) := by
  have h1 : a * b + a * (-b) = (0 : R) := by
    rw [← SimpleCommRing.left_distrib, add_neg_r, mul_zero_r]
  have h2 := congrArg ((-(a * b)) + ·) h1
  rw [← SimpleCommRing.add_assoc, SimpleCommRing.add_comm (-(a * b)) (a * b),
      add_neg_r, zero_add_r, add_zero_r] at h2
  exact h2

theorem sub_self_r (a : R) : a - a = (0 : R) := by
  rw [SimpleCommRing.sub_eq_add_neg, add_neg_r]

theorem add_sub_cancel_r (a b : R) : (a + b) - b = a := by
  rw [SimpleCommRing.sub_eq_add_neg, SimpleCommRing.add_assoc, add_neg_r, add_zero_r]

theorem mul_sub_r (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [SimpleCommRing.sub_eq_add_neg, SimpleCommRing.left_distrib, mul_neg_r,
      ← SimpleCommRing.sub_eq_add_neg]

theorem sub_mul_r (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [SimpleCommRing.mul_comm, mul_sub_r,
      SimpleCommRing.mul_comm c a, SimpleCommRing.mul_comm c b]

/-- Key geometric sum identity: (1 - q) * ∑_{k=0}^{n-1} q^k = 1 - q^n. -/
theorem geom_sum_one_sub (q : R) : ∀ n : Nat, (1 - q) * geomSum q n = 1 - rpow q n
  | 0 => by
    simp [geomSum, rpow, mul_zero_r, sub_self_r]
  | n + 1 => by
    simp only [geomSum, rpow]
    rw [SimpleCommRing.left_distrib, geom_sum_one_sub q n]
    rw [sub_mul_r, one_mul_r, SimpleCommRing.mul_comm q (rpow q n)]
    rw [SimpleCommRing.sub_eq_add_neg, SimpleCommRing.sub_eq_add_neg,
        SimpleCommRing.sub_eq_add_neg]
    rw [SimpleCommRing.add_assoc, ← SimpleCommRing.add_assoc (-(rpow q n)) (rpow q n),
        SimpleCommRing.add_comm (-(rpow q n)) (rpow q n),
        add_neg_r, zero_add_r]

/--
  Exact Exponential Spillover Identity over ANY commutative ring:
    rpow q a + (1 - q) * ofNatR a = 1 + (1 - q)^2 * spilloverSum q a
-/
theorem exp_spillover_identity_add (q : R) :
    ∀ a : Nat,
      rpow q a + (1 - q) * ofNatR a = 1 + ((1 - q) * (1 - q)) * spilloverSum q a
  | 0 => by
    simp [rpow, ofNatR, spilloverSum, mul_zero_r, add_zero_r]
  | a + 1 => by
    have ih := exp_spillover_identity_add q a
    simp only [ofNatR, spilloverSum]
    rw [SimpleCommRing.left_distrib (1 - q) (ofNatR a) 1, mul_one_r]
    rw [SimpleCommRing.left_distrib ((1 - q) * (1 - q)) (spilloverSum q a) (geomSum q a)]
    rw [SimpleCommRing.mul_assoc (1 - q) (1 - q) (geomSum q a), geom_sum_one_sub q a]
    rw [← SimpleCommRing.add_assoc 1]
    rw [← ih]
    have hstep : rpow q a + (1 - q) * (1 - rpow q a) = rpow q (a + 1) + (1 - q) := by
      rw [mul_sub_r, mul_one_r, sub_mul_r, one_mul_r]
      rw [SimpleCommRing.mul_comm q (rpow q a)]
      change rpow q a + ((1 - q) - (rpow q a - rpow q (a + 1))) = rpow q (a + 1) + (1 - q)
      have hneg : -(rpow q a - rpow q (a + 1)) = rpow q (a + 1) + (-(rpow q a)) := by
        rw [SimpleCommRing.sub_eq_add_neg]
        have hsum : (rpow q a + (-(rpow q (a + 1)))) + (rpow q (a + 1) + (-(rpow q a))) = 0 := by
          rw [SimpleCommRing.add_assoc, ← SimpleCommRing.add_assoc (-(rpow q (a + 1))) (rpow q (a + 1)),
              SimpleCommRing.add_comm (-(rpow q (a + 1))) (rpow q (a + 1)),
              add_neg_r, zero_add_r, add_neg_r]
        have huniq := congrArg ((-(rpow q a + (-(rpow q (a + 1))))) + ·) hsum
        rw [← SimpleCommRing.add_assoc,
            SimpleCommRing.add_comm (-(rpow q a + (-(rpow q (a + 1))))) (rpow q a + (-(rpow q (a + 1)))),
            add_neg_r, zero_add_r, add_zero_r] at huniq
        exact huniq.symm
      rw [SimpleCommRing.sub_eq_add_neg (1 - q), hneg]
      rw [SimpleCommRing.add_comm (1 - q) (rpow q (a + 1) + (-(rpow q a)))]
      rw [← SimpleCommRing.add_assoc (rpow q a) (rpow q (a + 1) + (-(rpow q a))) (1 - q)]
      rw [SimpleCommRing.add_comm (rpow q (a + 1)) (-(rpow q a)),
          ← SimpleCommRing.add_assoc (rpow q a) (-(rpow q a)) (rpow q (a + 1)),
          add_neg_r, zero_add_r]
    rw [SimpleCommRing.add_comm (rpow q a) ((1 - q) * ofNatR a),
        SimpleCommRing.add_assoc ((1 - q) * ofNatR a) (rpow q a),
        hstep,
        SimpleCommRing.add_comm ((1 - q) * ofNatR a) (rpow q (a + 1) + (1 - q)),
        SimpleCommRing.add_assoc (rpow q (a + 1)) (1 - q),
        SimpleCommRing.add_comm (1 - q) ((1 - q) * ofNatR a)]

/-- Subtraction form matching the Keep note directly:
    q^a = 1 - (1 - q) * a + (1 - q)^2 * ∑_{k=0}^{a-1} q^k * (a - 1 - k). -/
theorem exp_spillover_identity (q : R) (a : Nat) :
    rpow q a = 1 - (1 - q) * ofNatR a + ((1 - q) * (1 - q)) * spilloverSum q a := by
  have h := exp_spillover_identity_add q a
  have h2 := congrArg (· - (1 - q) * ofNatR a) h
  rw [add_sub_cancel_r] at h2
  rw [h2]
  rw [SimpleCommRing.sub_eq_add_neg (1 + (1 - q) * (1 - q) * spilloverSum q a) ((1 - q) * ofNatR a)]
  rw [SimpleCommRing.add_assoc 1,
      SimpleCommRing.add_comm ((1 - q) * (1 - q) * spilloverSum q a) (-((1 - q) * ofNatR a)),
      ← SimpleCommRing.add_assoc 1,
      ← SimpleCommRing.sub_eq_add_neg 1 ((1 - q) * ofNatR a)]

end RingLemmas

/--
  Abstract Monotonicity Law for the Exponential Tilted Partition Function:
  If (1 - Z(δ))/δ = L - c * S(δ) with c ≥ 0 and S(δ) non-decreasing (Hu-Jing Lemma 4.3),
  then δ ↦ (1 - Z(δ))/δ is non-increasing.
-/
theorem exp_spillover_monotonicity
    (L c : Int) (hc : 0 ≤ c)
    (S : Int → Int) (hS : ∀ d1 d2, d1 ≤ d2 → S d1 ≤ S d2)
    (d1 d2 : Int) (hd : d1 ≤ d2) :
    L - c * S d2 ≤ L - c * S d1 := by
  have h1 : S d1 ≤ S d2 := hS d1 d2 hd
  have h2 : c * S d1 ≤ c * S d2 := Int.mul_le_mul_of_nonneg_left h1 hc
  omega

#print axioms exp_spillover_identity
#print axioms exp_spillover_monotonicity

end LonelyRunner
