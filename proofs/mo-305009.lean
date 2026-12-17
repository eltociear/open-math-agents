import OMAStatements.S_mo_305009
/-- The scalar multiples of the unit form a closed commutative star subalgebra containing the approximate unit `pure 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_305009.main := by
  intro A _
  refine ⟨(⊥ : StarSubalgebra ℂ A).toNonUnitalStarSubalgebra, ?_, ?_, ?_⟩
  · have hset : (((⊥ : StarSubalgebra ℂ A).toNonUnitalStarSubalgebra : NonUnitalStarSubalgebra ℂ A) : Set A)
        = ((LinearMap.range (Algebra.linearMap ℂ A)) : Set A) := by
      ext x
      simp [Algebra.linearMap_apply]; exact StarSubalgebra.mem_bot
    rw [hset]
    exact Submodule.closed_of_finiteDimensional _
  · intro x hx y hy
    have hx' : x ∈ (⊥ : StarSubalgebra ℂ A) := hx
    have hy' : y ∈ (⊥ : StarSubalgebra ℂ A) := hy
    rw [StarSubalgebra.mem_bot, Set.mem_range] at hx' hy'
    obtain ⟨a, rfl⟩ := hx'
    obtain ⟨b, rfl⟩ := hy'
    rw [← map_mul, ← map_mul, mul_comm]
  · refine ⟨pure 1, (Filter.IsApproximateUnit.pure_one A), ?_⟩
    rw [Filter.mem_pure]
    exact (⊥ : StarSubalgebra ℂ A).one_mem
