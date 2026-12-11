/-
  Lonely Runner Conjecture: Narrow-Span Theorem (宽窄二分初等定理)
  If every speed v_i satisfies v_min ≤ v_i ≤ k * v_min (with v_min > 0),
  then at t = 1 / ((k + 1) * v_min), every runner satisfies:
      1 / (k + 1) ≤ t * v_i ≤ k / (k + 1),
  hence distance to the nearest integer is at least 1 / (k + 1).
  Zero external dependencies; verified in Lean 4.36.0.
-/

namespace LonelyRunner

/-- Exact integer-scaled form avoiding floats/reals:
    With t = 1 / ((k + 1) * vmin), the value t * v has denominator D = (k + 1) * vmin
    and numerator v. The condition 1/(k+1) ≤ v / D ≤ k/(k+1) is equivalent to:
      vmin ≤ v ∧ v ≤ k * vmin,
    which means both v ≥ vmin (= D / (k+1)) and D - v ≥ vmin (= D / (k+1)). -/
theorem narrow_span_lonely_nat
    (k vmin : Nat) (hk : 1 ≤ k) (hmin : 1 ≤ vmin)
    (v : Nat) (hlo : vmin ≤ v) (hhi : v ≤ k * vmin) :
    vmin ≤ v ∧ vmin ≤ (k + 1) * vmin - v := by
  constructor
  · exact hlo
  · have hmul : (k + 1) * vmin = k * vmin + vmin := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Multi-runner list version: if all speeds in V lie in [vmin, k * vmin],
    then every speed in V satisfies the exact lonely gap condition at t = 1/((k+1)*vmin). -/
theorem narrow_span_lonely_all
    (k vmin : Nat) (hk : 1 ≤ k) (hmin : 1 ≤ vmin)
    (V : List Nat) (hV : ∀ v ∈ V, vmin ≤ v ∧ v ≤ k * vmin) :
    ∀ v ∈ V, vmin ≤ v ∧ vmin ≤ (k + 1) * vmin - v := by
  intro v hv
  have ⟨hlo, hhi⟩ := hV v hv
  exact narrow_span_lonely_nat k vmin hk hmin v hlo hhi

#print axioms narrow_span_lonely_nat
#print axioms narrow_span_lonely_all

end LonelyRunner
