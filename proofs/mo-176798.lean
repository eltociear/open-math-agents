import OMAStatements.S_mo_176798
/-- Negabinary digits give the bijection for -2 (parity then halving); in R, z = x + 2 satisfies x z = z, so the digit set of z equals its shift and must be empty, giving x = -2, and then the integer cast is bijective. -/
theorem OMA.solution : type_of% @OMA.S_mo_176798.main := by
  open OMA.S_mo_176798 in
  have hshift : ∀ {R : Type _} [Ring R] (x : R) (s : Finset ℕ),
      ∑ i ∈ s.map ⟨Nat.succ, Nat.succ_injective⟩, x ^ i = x * ∑ i ∈ s, x ^ i := by
    intro R _ x s
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_succ']
  have hins : ∀ {R : Type _} [Ring R] (x : R) (s : Finset ℕ),
      ∑ i ∈ insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩), x ^ i =
        1 + x * ∑ i ∈ s, x ^ i := by
    intro R _ x s
    rw [Finset.sum_insert (by simp), hshift, pow_zero]
  have decomp : ∀ s : Finset ℕ, ∃ t : Finset ℕ,
      (s = t.map ⟨Nat.succ, Nat.succ_injective⟩ ∨
        s = insert 0 (t.map ⟨Nat.succ, Nat.succ_injective⟩)) ∧
      ∀ j ∈ t, j + 1 ∈ s := by
    intro s
    refine ⟨s.preimage Nat.succ Nat.succ_injective.injOn, ?_, ?_⟩
    · by_cases h0 : 0 ∈ s
      · right
        ext i
        cases i <;> simp [h0]
      · left
        ext i
        cases i <;> simp [h0]
    · intro j hj
      simpa using hj
  -- negabinary injectivity
  have inj : ∀ N : ℕ, ∀ s t : Finset ℕ, (∀ i ∈ s, i < N) → (∀ i ∈ t, i < N) →
      ∑ i ∈ s, (-2 : ℤ) ^ i = ∑ i ∈ t, (-2 : ℤ) ^ i → s = t := by
    intro N
    induction N with
    | zero =>
      intro s t hs ht _
      rw [Finset.eq_empty_of_forall_notMem (fun i hi => absurd (hs i hi) (Nat.not_lt_zero _)),
        Finset.eq_empty_of_forall_notMem (fun i hi => absurd (ht i hi) (Nat.not_lt_zero _))]
    | succ N ih =>
      intro s t hs ht hst
      obtain ⟨s', hs', hs'b⟩ := decomp s
      obtain ⟨t', ht', ht'b⟩ := decomp t
      have bs : ∀ i ∈ s', i < N := fun i hi => by have := hs _ (hs'b i hi); omega
      have bt : ∀ i ∈ t', i < N := fun i hi => by have := ht _ (ht'b i hi); omega
      rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
      · rw [hshift, hshift] at hst
        rw [ih s' t' bs bt (by omega)]
      · rw [hshift, hins] at hst
        omega
      · rw [hins, hshift] at hst
        omega
      · rw [hins, hins] at hst
        rw [ih s' t' bs bt (by omega)]
  have surj : ∀ n : ℕ, ∀ m : ℤ, m.natAbs = n → ∃ s : Finset ℕ, ∑ i ∈ s, (-2 : ℤ) ^ i = m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hm
      by_cases h0 : m = 0
      · exact ⟨∅, by simp [h0]⟩
      by_cases h1 : m = -1
      · exact ⟨{0, 1}, by simp [h1]⟩
      rcases Int.emod_two_eq_zero_or_one m with he | ho
      · obtain ⟨t, ht⟩ := ih (-(m / 2)).natAbs (by omega) (-(m / 2)) rfl
        refine ⟨t.map ⟨Nat.succ, Nat.succ_injective⟩, ?_⟩
        rw [hshift, ht]
        omega
      · obtain ⟨t, ht⟩ := ih ((1 - m) / 2).natAbs (by omega) ((1 - m) / 2) rfl
        refine ⟨insert 0 (t.map ⟨Nat.succ, Nat.succ_injective⟩), ?_⟩
        rw [hins, ht]
        omega
  have gen : IsSGenerator (-2 : ℤ) := by
    refine ⟨fun s t hst => ?_, fun m => surj _ m rfl⟩
    refine inj (s.sup id + t.sup id + 1) s t (fun i hi => ?_) (fun i hi => ?_) hst
    · have := Finset.le_sup (f := id) hi
      simp only [id] at this
      omega
    · have := Finset.le_sup (f := id) hi
      simp only [id] at this
      omega
  refine ⟨gen, by norm_num, ?_⟩
  intro R _ x hx hrel
  obtain ⟨s, hs⟩ := hx.2 (x + 1 + 1)
  beta_reduce at hs
  have hshiftR : ∀ s : Finset ℕ,
      ∑ i ∈ s.map ⟨Nat.succ, Nat.succ_injective⟩, x ^ i = x * ∑ i ∈ s, x ^ i := by
    intro s
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_succ']
  have hxz : x * (x + 1 + 1) = x + 1 + 1 := by
    rw [mul_add, mul_add, mul_one, ← sq]
    calc x ^ 2 + x + x = (x + x ^ 2) + x := by abel
      _ = (1 + 1) + x := by rw [hrel]
      _ = x + 1 + 1 := by abel
  have hmap : s.map ⟨Nat.succ, Nat.succ_injective⟩ = s := by
    apply hx.1
    show ∑ i ∈ s.map ⟨Nat.succ, Nat.succ_injective⟩, x ^ i = ∑ i ∈ s, x ^ i
    rw [hshiftR]
    show x * ∑ i ∈ s, x ^ i = ∑ i ∈ s, x ^ i
    rw [hs, hxz]
  have hempty : s = ∅ := by
    have h1 : ∑ i ∈ s.map ⟨Nat.succ, Nat.succ_injective⟩, i = ∑ i ∈ s, i := by rw [hmap]
    rw [Finset.sum_map] at h1
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact Finset.card_eq_zero.1 (by omega)
  have hx2 : x = -2 := by
    have h2 : x + 1 + 1 = 0 := by
      rw [← hs, hempty]
      simp
    rw [← one_add_one_eq_two]
    rw [add_assoc] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have hcast : ∀ t : Finset ℕ, ((∑ i ∈ t, (-2 : ℤ) ^ i : ℤ) : R) = ∑ i ∈ t, x ^ i := by
    intro t
    push_cast
    rw [hx2]
  have bij : Function.Bijective (Int.castRingHom R) := by
    constructor
    · intro a b hab
      obtain ⟨sa, rfl⟩ := gen.2 a
      obtain ⟨sb, rfl⟩ := gen.2 b
      simp only [eq_intCast] at hab
      rw [hcast, hcast] at hab
      rw [hx.1 hab]
    · intro r
      obtain ⟨t, rfl⟩ := hx.2 r
      exact ⟨_, by simp only [eq_intCast]; exact hcast t⟩
  refine ⟨RingEquiv.ofBijective _ bij, ?_⟩
  simp [hx2]
