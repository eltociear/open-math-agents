import OMAStatements.S_mo_437059
open OMA.S_mo_437059 in
/-- Reduce each root sum to power sums p₂, p₄ (and p₁, p₃ for type A), then evaluate on sparse test vectors / check the low-rank identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_437059.main := by
  have hpm : ∀ f : ℝ → ℝ, ∑ s ∈ pm, f s = f 1 + f (-1) := by
    intro f; simp only [pm]; rw [Finset.sum_pair (by norm_num)]
  -- symmetric pair sums over i < j
  have hpair : ∀ (n : ℕ) (g : Fin n → Fin n → ℝ), (∀ i j, g i j = g j i) →
      2 * ∑ i, ∑ j ∈ Finset.Ioi i, g i j = ∑ i, ∑ j, g i j - ∑ i, g i i := by
    intro n g hg
    have hI : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i, g i j = ∑ j, if i < j then g i j else 0 := by
      intro i
      rw [← Finset.sum_filter]
      congr 1; ext j; simp
    have hsplit : ∀ i j : Fin n, g i j = (if i < j then g i j else 0) + (if j < i then g j i else 0)
        + (if i = j then g i j else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, not_lt.mpr h.le]
      · subst h; simp
      · simp [h, h.ne', not_lt.mpr h.le, hg i j]
    have hc : ∑ i : Fin n, ∑ j : Fin n, (if j < i then g j i else 0)
        = ∑ i : Fin n, ∑ j : Fin n, (if i < j then g i j else 0) := Finset.sum_comm
    have hd : ∑ i : Fin n, ∑ j : Fin n, (if i = j then g i j else 0) = ∑ i, g i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]; simp
    have : ∑ i, ∑ j, g i j = ∑ i : Fin n, ∑ j : Fin n, (if i < j then g i j else 0)
        + ∑ i : Fin n, ∑ j : Fin n, (if j < i then g j i else 0)
        + ∑ i : Fin n, ∑ j : Fin n, (if i = j then g i j else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hsplit i j
    rw [this, hc, hd, Finset.sum_congr rfl fun i _ => hI i]
    ring
  have hLong : ∀ (n : ℕ) (l : Fin n → ℝ),
      sumLong l = 4 * ((n : ℝ) - 4) * ∑ i, l i ^ 4 + 12 * (∑ i, l i ^ 2) ^ 2 := by
    intro n l
    have hg : sumLong l = ∑ i, ∑ j ∈ Finset.Ioi i,
        (4 * l i ^ 4 + 24 * l i ^ 2 * l j ^ 2 + 4 * l j ^ 4) := by
      unfold sumLong
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hpm, hpm, hpm]; ring
    have h2 := hpair n (fun i j => 4 * l i ^ 4 + 24 * l i ^ 2 * l j ^ 2 + 4 * l j ^ 4)
      (fun i j => by ring)
    have hfull : ∑ i : Fin n, ∑ j : Fin n, (4 * l i ^ 4 + 24 * l i ^ 2 * l j ^ 2 + 4 * l j ^ 4)
        = 8 * n * ∑ i, l i ^ 4 + 24 * (∑ i, l i ^ 2) ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hdiag : ∑ i : Fin n, (4 * l i ^ 4 + 24 * l i ^ 2 * l i ^ 2 + 4 * l i ^ 4)
        = 32 * ∑ i, l i ^ 4 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfull, hdiag] at h2
    rw [hg]; linarith
  have hShort : ∀ (n : ℕ) (c : ℝ) (l : Fin n → ℝ), sumShort c l = 2 * c ^ 4 * ∑ i, l i ^ 4 := by
    intro n c l
    unfold sumShort
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hpm]; ring
  have hA : ∀ (n : ℕ) (l : Fin n → ℝ), sumA l = 2 * n * ∑ i, l i ^ 4
      - 8 * (∑ i, l i) * (∑ i, l i ^ 3) + 6 * (∑ i, l i ^ 2) ^ 2 := by
    intro n l
    unfold sumA
    have : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, (l i - l j) ^ 4 = ∑ j, (l i - l j) ^ 4 :=
      fun i => Finset.sum_erase _ (by simp)
    rw [Finset.sum_congr rfl fun i _ => this i]
    have e : ∀ i j : Fin n, (l i - l j) ^ 4 = l i ^ 4 + (-4 * l i ^ 3) * l j + (6 * l i ^ 2) * l j ^ 2
        + (-4 * l i) * l j ^ 3 + l j ^ 4 := fun i j => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    constructor
    · rintro ⟨N, hN⟩
      by_contra hc
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have h1 := hN (Fin.cons 1 (Fin.cons (-1) (fun _ => 0)))
        (by simp [Fin.sum_univ_succ])
      have h2 := hN (Fin.cons 1 (Fin.cons 1 (Fin.cons (-1) (Fin.cons (-1) (fun _ => 0)))))
        (by simp [Fin.sum_univ_succ] <;> ring)
      rw [hA] at h1 h2
      simp [Fin.sum_univ_succ] at h1 h2
      push_cast at h1 h2
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · intro hn2
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · show Admits (sumA : (Fin 2 → ℝ) → ℝ) (fun l => ∑ i, l i = 0)
        refine ⟨8, fun (l : Fin 2 → ℝ) hl => ?_⟩
        rw [hA]
        simp only [Fin.sum_univ_two] at hl ⊢
        have h1 : l 1 = -l 0 := by linarith
        rw [h1]; push_cast; ring
      · show Admits (sumA : (Fin 3 → ℝ) → ℝ) (fun l => ∑ i, l i = 0)
        refine ⟨9, fun (l : Fin 3 → ℝ) hl => ?_⟩
        rw [hA]
        simp only [Fin.sum_univ_three] at hl ⊢
        have h2 : l 2 = -l 0 - l 1 := by linarith
        rw [h2]; push_cast; ring
  · intro n hn ⟨N, hN⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h1 := hN (Fin.cons 1 (fun _ => 0)) trivial
    have h2 := hN (Fin.cons 1 (Fin.cons 1 (fun _ => 0))) trivial
    beta_reduce at h1 h2
    rw [hLong, hShort] at h1 h2
    simp [Fin.sum_univ_succ] at h1 h2
    push_cast at h1 h2
    have h7 : (2 * (k : ℝ)) = 3 := by nlinarith
    have : 2 * k = 3 := by exact_mod_cast h7
    omega
  · intro n hn ⟨N, hN⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h1 := hN (Fin.cons 1 (fun _ => 0)) trivial
    have h2 := hN (Fin.cons 1 (Fin.cons 1 (fun _ => 0))) trivial
    beta_reduce at h1 h2
    rw [hLong, hShort] at h1 h2
    simp [Fin.sum_univ_succ] at h1 h2
    push_cast at h1 h2
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · intro n hn
    constructor
    · rintro ⟨N, hN⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have h1 := hN (Fin.cons 1 (fun _ => 0)) trivial
      have h2 := hN (Fin.cons 1 (Fin.cons 1 (fun _ => 0))) trivial
      rw [hLong] at h1 h2
      simp [Fin.sum_univ_succ] at h1 h2
      push_cast at h1 h2
      have h7 : (k : ℝ) = 2 := by nlinarith
      have : k = 2 := by exact_mod_cast h7
      omega
    · rintro rfl
      refine ⟨12, fun l _ => ?_⟩
      rw [hLong]; push_cast; ring
  · refine ⟨90, fun l hl => ?_⟩
    simp only [Fin.sum_univ_three] at hl ⊢
    unfold sumG2
    simp only [hpm]
    have h2 : l 2 = -l 0 - l 1 := by linarith
    rw [h2]; ring
  · refine ⟨15, fun l _ => ?_⟩
    unfold sumF4
    rw [hLong, hShort]
    simp only [hpm, Fin.sum_univ_four]
    push_cast; ring
