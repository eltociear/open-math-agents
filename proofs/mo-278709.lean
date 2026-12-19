import OMAStatements.S_mo_278709
import Mathlib
/-- Iterating I ≤ (e) + I² with nilpotence gives I = (e); then φ(a e) = fst(φ a) ε yields injectivity (via e² = 0) and surjectivity (lift both coordinates). -/
theorem OMA.solution : type_of% @OMA.S_mo_278709.main := by
  intro A B _ _ φ I e hnil hI hsurj hee hφe hle
  have heI : e ∈ I := by rw [hI, hφe]; simp
  have hJ : Ideal.span {e} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr heI
  have hiter : ∀ n : ℕ, I ≤ Ideal.span {e} ⊔ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]; exact le_sup_right
    | succ n ih =>
      calc I ≤ Ideal.span {e} ⊔ I * I := hle
        _ ≤ Ideal.span {e} ⊔ I * (Ideal.span {e} ⊔ I ^ (n + 1)) :=
          sup_le_sup_left (Ideal.mul_mono_right ih) _
        _ = Ideal.span {e} ⊔ (I * Ideal.span {e} ⊔ I ^ (n + 1 + 1)) := by
          rw [Ideal.mul_sup, ← pow_succ']
        _ ≤ Ideal.span {e} ⊔ I ^ (n + 1 + 1) := by
          have hm : I * Ideal.span {e} ≤ Ideal.span {e} := Ideal.mul_le_inf.trans inf_le_right
          exact sup_le le_sup_left (sup_le (le_trans hm le_sup_left) le_sup_right)
  have hIe : I = Ideal.span {e} := by
    obtain ⟨n, hn⟩ := hnil
    refine le_antisymm ?_ hJ
    have h1 := hiter n
    have h2 : I ^ (n + 1) ≤ I ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
    rw [hn, le_bot_iff] at h2
    rwa [h2, sup_bot_eq] at h1
  have hφmul : ∀ a : A, φ (a * e) = TrivSqZeroExt.inr (TrivSqZeroExt.fst (φ a)) := by
    intro a
    rw [map_mul, hφe]
    ext <;> simp
  refine ⟨hIe, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hxI : x ∈ I := by rw [hI, hx]; rfl
    rw [hIe, Ideal.mem_span_singleton'] at hxI
    obtain ⟨a, rfl⟩ := hxI
    rw [hφmul] at hx
    have ha0 : TrivSqZeroExt.fst (φ a) = 0 := by
      have := congrArg TrivSqZeroExt.snd hx
      simpa using this
    have haI : a ∈ I := (hI a).mpr ha0
    rw [hIe, Ideal.mem_span_singleton'] at haI
    obtain ⟨a', rfl⟩ := haI
    rw [mul_assoc, hee, mul_zero]
  · intro z
    obtain ⟨x1, hx1⟩ := hsurj (TrivSqZeroExt.fst z)
    obtain ⟨y, hy⟩ := hsurj (TrivSqZeroExt.snd z - TrivSqZeroExt.snd (φ x1))
    refine ⟨x1 + y * e, ?_⟩
    rw [map_add, hφmul, hy]
    ext
    · simp [hx1]
    · simp
