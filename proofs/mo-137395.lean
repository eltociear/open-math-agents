import OMAStatements.S_mo_137395
/-- `V^{⊗k}` for `V = k[1]` is one-dimensional in degree `k`; for `T̄(V)` (dim 1 in each degree ≥ 1)
the `k+1`-th tensor power has dimension `C(n-1,k)` (Pascal), summing to `2^(n-1)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_137395.main := by
  open OMA.S_mo_137395 in
  have hT0 : ∀ k n, tensorPowDim degOneDim k n = if n = k then 1 else 0 := by
    intro k
    induction k with
    | zero => intro n; simp [tensorPowDim]
    | succ k ih =>
      intro n
      simp only [tensorPowDim]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [degOneDim]
      · rw [Finset.sum_eq_single 1]
        · simp only [degOneDim, ih]
          split_ifs <;> omega
        · intro b _ hb; simp [degOneDim, hb]
        · intro h; simp at h; omega
  have hR0 : ∀ n, 1 ≤ n → redTensorDim degOneDim n = 1 := by
    intro n hn
    unfold redTensorDim
    rw [Finset.sum_eq_single n]
    · simp [hT0]
    · intro b _ hb; simp [hT0]; omega
    · intro h; simp at h; omega
  have hd1 : ∀ i, redTensorDim degOneDim i = if i = 0 then 0 else 1 := by
    intro i
    split_ifs with h
    · subst h; simp [redTensorDim]
    · exact hR0 i (by omega)
  have hshift : ∀ (g : ℕ → ℕ) n, ∑ i ∈ Finset.range (n + 1), redTensorDim degOneDim i * g (n - i)
      = ∑ j ∈ Finset.range n, g j := by
    intro g n
    rw [Finset.sum_range_succ', hd1 0, if_pos rfl, zero_mul, add_zero]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    simp at hi
    rw [hd1, if_neg (by omega), one_mul]
    congr 1; omega
  have hT1 : ∀ k n, tensorPowDim (redTensorDim degOneDim) (k + 1) n
      = if n = 0 then 0 else (n - 1).choose k := by
    intro k
    induction k with
    | zero =>
      intro n
      rw [tensorPowDim.eq_2, hshift]
      cases n with
      | zero => simp
      | succ n =>
        rw [Finset.sum_eq_single 0]
        · simp [tensorPowDim]
        · intro b hb hbn; simp [tensorPowDim, hbn]
        · intro h; simp at h
    | succ k ih =>
      have hsum : ∀ n, ∑ j ∈ Finset.range n, tensorPowDim (redTensorDim degOneDim) (k + 1) j
          = if n = 0 then 0 else (n - 1).choose (k + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn, ih]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            simp [Nat.choose_succ_succ, add_comm]
      intro n
      rw [tensorPowDim.eq_2, hshift, hsum]
  have hR1 : ∀ n, 1 ≤ n → redTensorDim (redTensorDim degOneDim) n = 2 ^ (n - 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [redTensorDim]
    have : ∑ k ∈ Finset.Icc 1 (m + 1), tensorPowDim (redTensorDim degOneDim) k (m + 1)
        = ∑ k ∈ Finset.range (m + 1), tensorPowDim (redTensorDim degOneDim) (k + 1) (m + 1) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (f := fun k => tensorPowDim (redTensorDim degOneDim) k (m + 1))]
      rfl
    rw [this]
    simp only [hT1, if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    exact Nat.sum_range_choose m
  refine ⟨hR0, hR1, fun h => ?_⟩
  have := congrFun h 2
  rw [hR1 2 (by norm_num), hR0 2 (by norm_num)] at this
  norm_num at this
