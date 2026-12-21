import OMAStatements.S_mo_136175
/-- Exactness forces F and G to be the identity on nonzero spaces, so the eigenvalue q^0 (resp. q^2, q^-2) violates the weight bounds. -/
theorem OMA.solution : type_of% @OMA.S_mo_136175.main := by
  refine ⟨?_, ?_⟩
  · intro k _ x y
    constructor
    · rintro ⟨u, z, h, rfl, rfl⟩
      exact mul_eq_zero.mp (by simpa using h)
    · intro h
      exact ⟨0, 0, by rcases h with rfl | rfl <;> simp, rfl, rfl⟩
  · intro K V W _ _ _ _ _ q F G r δ h1 h2 h3 h4 hF hG
    have rinj : Function.Injective r := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      obtain ⟨t, ht⟩ := (h1 v).mp hv
      simpa using ht.symm
    have dinj : Function.Injective δ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      obtain ⟨t, ht⟩ := (h3 v).mp hv
      simpa using ht.symm
    have Fid : ∀ v, F v = v := fun v => rinj (hF v)
    have Gid : ∀ u, G u = u := fun u => dinj (hG u)
    obtain ⟨v, hv⟩ := (h2 ((1 : K), (1 : K))).mp (by simp)
    obtain ⟨u, hu⟩ := (h4 (1 : K)).mp (by simp)
    have v0 : v ≠ 0 := by rintro rfl; simp at hv; exact absurd (congrArg Prod.fst hv) (by simp)
    have u0 : u ≠ 0 := by rintro rfl; simp at hu
    refine ⟨?_, ?_⟩
    · rintro w ⟨hw1, hw2⟩
      have a := hw1 0 v v0 (by simp [Fid])
      have b := hw2 0 u u0 (by simp [Gid])
      omega
    · rintro w ⟨hw1, hw2⟩
      have a := hw1 2 u u0 (by simp [Gid])
      have b := hw2 (-2) v v0 (by simp [Fid])
      omega
