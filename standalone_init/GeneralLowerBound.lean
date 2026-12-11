/-
  Lonely Runner Conjecture: General-n Formalized Lower Bounds in Lean 4.36.0
  Zero external dependencies (Init only), zero `sorry`, standard axioms only.

  Proved theorems (for arbitrary n = k + 1):
  1. `general_n_union_bound`: For EVERY k ≥ 1, EVERY list V of k positive speeds,
     and EVERY scale m ≥ 1, letting P = m * ∏ V and N = 2 * k * P + 1,
     there exists a ∈ {1, ..., N - 1} such that for every v ∈ V,
       P ≤ (a * v) % N  ∧  (a * v) % N ≤ N - P,
     establishing ML(V) ≥ P / (2*k*P + 1) → 1 / (2*k) for ALL n = k + 1 ≥ 2.
  2. `general_n_prime_gate_coprime`: For EVERY p ≥ 3 and every speed list V
     with p ∤ v for all v ∈ V, at t = 1 / p every runner satisfies
       1 ≤ v % p ∧ v % p ≤ p - 1,
     strictly beating 1/(2k) to ML(V) ≥ 1 / (2*k - 1) when p = 2*k - 1.
-/

namespace LonelyRunnerGeneral

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_pos : ∀ (V : List Nat), (∀ v ∈ V, 0 < v) → 0 < listProd V
  | [], _ => Nat.zero_lt_one
  | x :: xs, h => by
    have hx : 0 < x := h x (List.Mem.head xs)
    have hxs : 0 < listProd xs := listProd_pos xs (fun v hv => h v (List.Mem.tail x hv))
    exact Nat.mul_pos hx hxs

theorem dvd_listProd : ∀ {V : List Nat} {v : Nat}, v ∈ V → v ∣ listProd V
  | _ :: _, _, List.Mem.head _ => Nat.dvd_mul_right _ _
  | x :: xs, _, List.Mem.tail _ hv =>
    Nat.dvd_trans (dvd_listProd hv) (Nat.dvd_mul_left (listProd xs) x)

/-- If v ∣ M, then Nat.gcd v (M + 1) = 1. -/
theorem gcd_add_one_eq_one {v M : Nat} (hdvd : v ∣ M) : Nat.gcd v (M + 1) = 1 := by
  have h1 : Nat.gcd v (M + 1) ∣ v := Nat.gcd_dvd_left v (M + 1)
  have h2 : Nat.gcd v (M + 1) ∣ M := Nat.dvd_trans h1 hdvd
  have h3 : Nat.gcd v (M + 1) ∣ M + 1 := Nat.gcd_dvd_right v (M + 1)
  have h4 : Nat.gcd v (M + 1) ∣ 1 := (Nat.dvd_add_right h2).mp h3
  exact Nat.eq_one_of_dvd_one h4

/-- Modular cancellation when gcd v N = 1:
    if a < N, b < N, and (a * v) % N = (b * v) % N, then a = b. -/
theorem mul_mod_inj {v N a b : Nat} (hcop : Nat.gcd v N = 1)
    (ha : a < N) (hb : b < N) (heq : (a * v) % N = (b * v) % N) : a = b := by
  have haux : ∀ x y : Nat, x < N → y < N → x ≤ y → (x * v) % N = (y * v) % N → x = y := by
    intro x y hx hy hle hmod
    have hsub : (y - x) * v % N = 0 := by
      have h1 : (x * v + (y - x) * v) % N = (y * v) % N := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hle]
      have h2 : (x * v + (y - x) * v) % N = (x * v) % N := by
        rw [h1, ← hmod]
      have h3 : ((x * v) % N + ((y - x) * v) % N) % N = (x * v) % N := by
        rw [← Nat.add_mod, h2]
      have hlt1 : (x * v) % N < N := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le x) hx)
      have hlt2 : ((y - x) * v) % N < N := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le x) hx)
      by_cases hsum : (x * v) % N + ((y - x) * v) % N < N
      · rw [Nat.mod_eq_of_lt hsum] at h3
        omega
      · have hge : N ≤ (x * v) % N + ((y - x) * v) % N := Nat.le_of_not_lt hsum
        have hlt3 : (x * v) % N + ((y - x) * v) % N - N < N := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt3] at h3
        omega
    have hdvd : N ∣ (y - x) * v := Nat.dvd_of_mod_eq_zero hsub
    have hcop' : Nat.Coprime N v := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      exact hcop
    have hdvd2 : N ∣ y - x := hcop'.dvd_of_dvd_mul_right hdvd
    have hlt : y - x < N := by omega
    have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
    omega
  rcases Nat.le_total a b with hle | hle
  · exact haux a b ha hb hle heq
  · exact (haux b a hb ha hle heq.symm).symm

/-- Count of elements in a list satisfying a decidable predicate. -/
def countP {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countP p xs

theorem countP_le_length {α : Type} (p : α → Bool) : ∀ l : List α, countP p l ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [countP, List.length]
    have ih := countP_le_length p xs
    cases p x <;> simp <;> omega

theorem exists_false_of_countP_lt {α : Type} (p : α → Bool) :
    ∀ l : List α, countP p l < l.length → ∃ x ∈ l, p x = false
  | [], h => by simp [countP] at h
  | x :: xs, h => by
    simp only [countP, List.length] at h
    cases hpx : p x
    · exact ⟨x, List.Mem.head xs, hpx⟩
    · simp [hpx] at h
      have hlt : countP p xs < xs.length := by omega
      obtain ⟨y, hy, hpy⟩ := exists_false_of_countP_lt p xs hlt
      exact ⟨y, List.Mem.tail x hy, hpy⟩

/-- Union bound for countP over a list of predicates. -/
def anyBad {α : Type} (ps : List (α → Bool)) (x : α) : Bool :=
  ps.any (fun p => p x)

theorem countP_anyBad_le_sum {α : Type} :
    ∀ (ps : List (α → Bool)) (l : List α),
      countP (anyBad ps) l ≤ (ps.map (fun p => countP p l)).foldr (· + ·) 0
  | [], l => by
    have h0 : ∀ xs : List α, countP (anyBad []) xs = 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp [countP, anyBad, ih]
    rw [h0 l]
    exact Nat.zero_le _
  | p :: ps, l => by
    have hstep : ∀ xs : List α,
        countP (anyBad (p :: ps)) xs ≤ countP p xs + countP (anyBad ps) xs := by
      intro xs; induction xs with
      | nil => simp [countP]
      | cons x xs ih =>
        simp only [countP, anyBad, List.any_cons]
        have hhead : (if (p x || ps.any (fun q => q x)) = true then 1 else 0) ≤
            (if p x = true then 1 else 0) + (if ps.any (fun q => q x) = true then 1 else 0) := by
          cases p x <;> cases ps.any (fun q => q x) <;> decide
        exact Nat.le_trans (Nat.add_le_add hhead ih) (Nat.le_of_eq (Nat.add_add_add_comm _ _ _ _))
    have ih := countP_anyBad_le_sum ps l
    have hs := hstep l
    simp only [List.map_cons, List.foldr_cons]
    omega

/-- Range [1, 2, ..., n]. -/
def range1 (n : Nat) : List Nat :=
  (List.range n).map (· + 1)

theorem length_range1 (n : Nat) : (range1 n).length = n := by
  simp [range1]

theorem mem_range1 {n a : Nat} : a ∈ range1 n ↔ 1 ≤ a ∧ a ≤ n := by
  simp only [range1, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨a - 1, by omega, by omega⟩

/-- Bad predicate for speed v modulo N with threshold P. -/
def isBad (N P v a : Nat) : Bool :=
  let r := (a * v) % N
  decide (r < P ∨ N - P < r)

theorem countP_map_inj {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ (l : List α), countP (fun a => q (f a)) l = countP q (l.map f)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, countP, countP_map_inj f q xs]

/-- Count of bad residues r ∈ {1, ..., N - 1} with r < P ∨ N - P < r is at most 2 * (P - 1). -/
theorem countP_bad_residues (N P : Nat) (hP : 1 ≤ P) (h2P : 2 * P ≤ N) :
    countP (fun r => decide (r < P ∨ N - P < r)) (range1 (N - 1)) ≤ 2 * (P - 1) := by
  have hsplit : ∀ l : List Nat,
      countP (fun r => decide (r < P ∨ N - P < r)) l ≤
        countP (fun r => decide (r < P)) l +
        countP (fun r => decide (N - P < r)) l := by
    intro l
    induction l with
    | nil => simp [countP]
    | cons x xs ih =>
      simp only [countP]
      have hhead : (if decide (x < P ∨ N - P < x) = true then 1 else 0) ≤
          (if decide (x < P) = true then 1 else 0) + (if decide (N - P < x) = true then 1 else 0) := by
        by_cases h1 : x < P <;> by_cases h2 : N - P < x <;> simp [h1, h2]
      omega
  have happ : ∀ (p : Nat → Bool) (l1 l2 : List Nat),
      countP p (l1 ++ l2) = countP p l1 + countP p l2 := by
    intro p l1 l2; induction l1 with
    | nil => simp [countP]
    | cons x xs ih1 => simp [countP, ih1, Nat.add_assoc]
  have hlow : ∀ m : Nat, countP (fun r => decide (r < P)) (range1 m) ≤ P - 1 := by
    intro m
    induction m with
    | zero => simp [range1, countP]
    | succ m ih =>
      have hr : range1 (m + 1) = range1 m ++ [m + 1] := by
        simp [range1, List.range_succ]
      rw [hr, happ]
      simp only [countP]
      by_cases hm : m + 1 < P
      · have hle : countP (fun r => decide (r < P)) (range1 m) ≤ (range1 m).length :=
          countP_le_length _ _
        rw [length_range1] at hle
        simp [hm]; omega
      · simp [hm]; exact ih
  have hhi : ∀ m : Nat, m ≤ N - 1 →
      countP (fun r => decide (N - P < r)) (range1 m) ≤ m - min m (N - P) := by
    intro m _
    induction m with
    | zero => simp [range1, countP]
    | succ m ih =>
      have hr : range1 (m + 1) = range1 m ++ [m + 1] := by
        simp [range1, List.range_succ]
      rw [hr, happ]
      simp only [countP]
      by_cases hm : N - P < m + 1
      · simp [hm]; omega
      · simp [hm]; omega
  have h1 := hsplit (range1 (N - 1))
  have h2 := hlow (N - 1)
  have h3 := hhi (N - 1) (Nat.le_refl _)
  omega

/-- If l1 has no duplicates and every element of l1 lies in l2, then countP q l1 ≤ countP q l2. -/
theorem countP_le_of_nodup_sublist {α : Type} [DecidableEq α] (q : α → Bool) :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → countP q l1 ≤ countP q l2
  | [], _, _, _ => by simp [countP]
  | x :: xs, l2, hnd, hsub => by
    have hx_in : x ∈ l2 := hsub x (List.Mem.head xs)
    have hnotmem : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have herase : ∀ (y : α) (l : List α), y ∈ l →
        countP q l = (if q y then 1 else 0) + countP q (l.erase y) := by
      intro y l hy
      induction l with
      | nil => cases hy
      | cons z zs ih =>
        simp only [List.erase_cons]
        by_cases hzy : z == y
        · have heq : z = y := eq_of_beq hzy
          subst heq
          simp [countP]
        · have hne : z ≠ y := fun h => hzy (beq_iff_eq.mpr h)
          have hy' : y ∈ zs := by
            cases hy with
            | head => exact absurd rfl hne
            | tail _ h => exact h
          have hfalse : (z == y) = false := by
            cases hb : (z == y)
            · rfl
            · exact absurd hb hzy
          rw [hfalse]
          simp only [Bool.false_eq_true, ↓reduceIte, countP]
          have := ih hy'
          omega
    rw [herase x l2 hx_in]
    simp only [countP]
    have hsub_xs : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnotmem (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.Mem.tail x hy))
    have ih := countP_le_of_nodup_sublist q xs (l2.erase x) hnd_xs hsub_xs
    omega

theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    simp only [List.map_cons, List.nodup_cons]
    have hnotmem : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    constructor
    · intro hfx
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hfx
      have heq : y = x := hinj y (List.Mem.tail x hy) x (List.Mem.head xs) hfy
      exact hnotmem (heq ▸ hy)
    · exact nodup_map_on xs hnd_xs (fun a ha b hb => hinj a (List.Mem.tail x ha) b (List.Mem.tail x hb))

theorem nodup_range1 (n : Nat) : (range1 n).Nodup := by
  unfold range1
  exact nodup_map_on (List.range n) List.nodup_range (fun a _ b _ h => by omega)

/-- For gcd v N = 1 and 2 * P ≤ N, at most 2 * (P - 1) values a ∈ {1, ..., N - 1} are bad for v. -/
theorem countP_isBad_le (N P v : Nat) (hP : 1 ≤ P) (h2P : 2 * P ≤ N) (hcop : Nat.gcd v N = 1) :
    countP (isBad N P v) (range1 (N - 1)) ≤ 2 * (P - 1) := by
  let f : Nat → Nat := fun a => (a * v) % N
  let q : Nat → Bool := fun r => decide (r < P ∨ N - P < r)
  have hrew : countP (isBad N P v) (range1 (N - 1)) = countP q ((range1 (N - 1)).map f) :=
    countP_map_inj f q (range1 (N - 1))
  rw [hrew]
  have hnd : ((range1 (N - 1)).map f).Nodup := by
    apply nodup_map_on (range1 (N - 1)) (nodup_range1 (N - 1))
    intro a ha b hb hfab
    have ha' := mem_range1.mp ha
    have hb' := mem_range1.mp hb
    exact mul_mod_inj hcop (by omega) (by omega) hfab
  have hsub : ∀ r ∈ (range1 (N - 1)).map f, r ∈ range1 (N - 1) := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have ha' := mem_range1.mp ha
    apply mem_range1.mpr
    have hlt : (a * v) % N < N := Nat.mod_lt _ (by omega)
    have hne0 : (a * v) % N ≠ 0 := by
      intro h0
      have hdvd : N ∣ a * v := Nat.dvd_of_mod_eq_zero h0
      have hcop' : Nat.Coprime N v := by
        unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hcop
      have hdvd_a : N ∣ a := hcop'.dvd_of_dvd_mul_right hdvd
      have ha0 : a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_a (by omega)
      omega
    change 1 ≤ (a * v) % N ∧ (a * v) % N ≤ N - 1
    exact ⟨by omega, by omega⟩
  exact Nat.le_trans (countP_le_of_nodup_sublist q _ _ hnd hsub) (countP_bad_residues N P hP h2P)

/-- Helper: foldr (+) 0 on a list where every element ≤ B is ≤ length * B. -/
theorem foldr_add_le_mul_length (B : Nat) :
    ∀ (l : List Nat), (∀ x ∈ l, x ≤ B) → l.foldr (· + ·) 0 ≤ l.length * B
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.foldr_cons, List.length_cons]
    have hx : x ≤ B := h x (List.Mem.head xs)
    have ih := foldr_add_le_mul_length B xs (fun y hy => h y (List.Mem.tail x hy))
    have hmul : (xs.length + 1) * B = xs.length * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega

/--
  MAIN THEOREM 1 (General-n Wills 1/(2k) Lower Bound, ALL n = k + 1 ≥ 2):
  For EVERY k ≥ 1, EVERY list V of k positive speeds, and EVERY scale m ≥ 1,
  with P = m * ∏ V and N = 2 * k * P + 1, there exists a ∈ {1, ..., N - 1}
  such that EVERY v ∈ V satisfies:
      P ≤ (a * v) % N   ∧   (a * v) % N ≤ N - P.
  Thus ||(a / N) * v|| ≥ P / (2*k*P + 1), approaching 1 / (2*k) as m → ∞.
-/
theorem general_n_union_bound
    (V : List Nat) (hV_ne : 1 ≤ V.length) (hV_pos : ∀ v ∈ V, 0 < v)
    (m : Nat) (hm : 1 ≤ m) :
    let k := V.length
    let P := m * listProd V
    let N := 2 * k * P + 1
    ∃ a : Nat, 1 ≤ a ∧ a ≤ N - 1 ∧
      ∀ v ∈ V, P ≤ (a * v) % N ∧ (a * v) % N ≤ N - P := by
  intro k P N
  have hP_pos : 1 ≤ P := Nat.mul_pos hm (listProd_pos V hV_pos)
  have h2P : 2 * P ≤ N := by
    have : 2 * P ≤ 2 * k * P := by
      have hk1 : 1 ≤ k := hV_ne
      have : 2 * 1 ≤ 2 * k := Nat.mul_le_mul_left 2 hk1
      calc 2 * P = (2 * 1) * P := by simp
        _ ≤ (2 * k) * P := Nat.mul_le_mul_right P this
    omega
  let ps : List (Nat → Bool) := V.map (isBad N P)
  have hsum_le : (ps.map (fun p => countP p (range1 (N - 1)))).foldr (· + ·) 0 ≤ k * (2 * (P - 1)) := by
    have hlen : (ps.map (fun p => countP p (range1 (N - 1)))).length = k := by
      simp [ps, k]
    rw [← hlen]
    apply foldr_add_le_mul_length (2 * (P - 1))
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hdvd_P : v ∣ P := Nat.dvd_trans (dvd_listProd hv) (Nat.dvd_mul_left (listProd V) m)
    have hdvd_M : v ∣ 2 * k * P := Nat.dvd_trans hdvd_P (Nat.dvd_mul_left P (2 * k))
    have hcop : Nat.gcd v N = 1 := gcd_add_one_eq_one hdvd_M
    exact countP_isBad_le N P v hP_pos h2P hcop
  have htot_le : countP (anyBad ps) (range1 (N - 1)) ≤ k * (2 * (P - 1)) :=
    Nat.le_trans (countP_anyBad_le_sum ps (range1 (N - 1))) hsum_le
  have hlt : countP (anyBad ps) (range1 (N - 1)) < (range1 (N - 1)).length := by
    rw [length_range1]
    have h1 : k * (2 * (P - 1)) + 2 * k = 2 * k * P := by
      have : 2 * (P - 1) + 2 = 2 * P := by omega
      calc k * (2 * (P - 1)) + 2 * k
          = k * (2 * (P - 1)) + k * 2 := by rw [Nat.mul_comm 2 k]
        _ = k * (2 * (P - 1) + 2) := by rw [← Nat.mul_add]
        _ = k * (2 * P) := by rw [this]
        _ = 2 * k * P := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    omega
  obtain ⟨a, ha_mem, ha_ok⟩ := exists_false_of_countP_lt (anyBad ps) (range1 (N - 1)) hlt
  have ha_rng := mem_range1.mp ha_mem
  refine ⟨a, ha_rng.1, ha_rng.2, ?_⟩
  intro v hv
  have hnotbad : isBad N P v a = false := by
    cases h : isBad N P v a
    · rfl
    · have hp_mem : isBad N P v ∈ ps := List.mem_map.mpr ⟨v, hv, rfl⟩
      have hany : anyBad ps a = true := List.any_eq_true.mpr ⟨isBad N P v, hp_mem, h⟩
      rw [hany] at ha_ok
      cases ha_ok
  unfold isBad at hnotbad
  simp only [decide_eq_false_iff_not, not_or, Nat.not_lt] at hnotbad
  exact hnotbad

/--
  MAIN THEOREM 2 (Strict beat over 1/(2k) via Prime Gate p = 2*k - 1):
  If p ≥ 3 and every v ∈ V is not divisible by p, then at t = 1 / p
  every runner satisfies 1 ≤ v % p ∧ v % p ≤ p - 1, giving ML(V) ≥ 1 / p.
-/
theorem general_n_prime_gate_coprime
    (p : Nat) (hp : 3 ≤ p) (V : List Nat) (hndvd : ∀ v ∈ V, ¬ (p ∣ v)) :
    ∀ v ∈ V, 1 ≤ v % p ∧ v % p ≤ p - 1 := by
  intro v hv
  have hlt : v % p < p := Nat.mod_lt v (by omega)
  have hne0 : v % p ≠ 0 := fun h0 => hndvd v hv (Nat.dvd_of_mod_eq_zero h0)
  omega

#print axioms general_n_union_bound
#print axioms general_n_prime_gate_coprime

end LonelyRunnerGeneral
