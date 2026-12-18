import OMAStatements.S_mo_514072
namespace OMA.P_mo_514072

theorem diff_self (A : Type*) [CommRing A] [IsDedekindDomain A] :
    differentIdeal A A = ⊤ := by
  have hEq : FractionRing.liftAlgebra A (FractionRing A) = Algebra.id (FractionRing A) := by
    apply Algebra.algebra_ext
    intro r
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) r
    show IsFractionRing.lift _ (IsLocalization.mk' (FractionRing A) a s) =
      IsLocalization.mk' (FractionRing A) a s
    rw [IsFractionRing.lift_mk', IsFractionRing.mk'_eq_div]
  have : @Algebra.IsSeparable (FractionRing A) (FractionRing A) _ _
      (FractionRing.liftAlgebra A (FractionRing A)) := by
    rw [hEq]; exact Algebra.isSeparable_self _
  have h := differentIdeal_eq_differentIdeal_mul_differentIdeal (A := A) (B := A) A
  have hmap : (differentIdeal A A).map (algebraMap A A) = differentIdeal A A := by
    rw [Algebra.algebraMap_self, Ideal.map_id]
  rw [hmap] at h
  have hne : differentIdeal A A ≠ ⊥ := differentIdeal_ne_bot
  have h2 : differentIdeal A A * differentIdeal A A = differentIdeal A A * 1 := by
    rw [mul_one]; exact h.symm
  have := mul_left_cancel₀ (by simpa using hne) h2
  simpa using this

end OMA.P_mo_514072

/-- ℤ_p over itself has trivial different, so every finite factor is 1; the rest is Mathlib's functional equation for ζ. -/
theorem OMA.solution : type_of% @OMA.S_mo_514072.main := by
  have hD : ∀ (p : ℕ) [Fact p.Prime], differentIdeal ℤ_[p] ℤ_[p] = ⊤ :=
    fun p _ => OMA.P_mo_514072.diff_self _
  have hf : ∀ s, OMA.S_mo_514072.finiteFactor s = fun _ => 1 := by
    intro s; funext p
    simp only [OMA.S_mo_514072.finiteFactor]
    rw [hD]
    simp [Submodule.cardQuot_top]
  refine ⟨hD, fun s => by rw [hf]; exact hasProd_one, ?_⟩
  intro s hs hs1
  dsimp only
  rw [hf, tprod_one, mul_one]
  refine ⟨?_, ?_⟩ <;>
  · rw [riemannZeta_one_sub hs hs1]
    have h2 : (2 : ℂ) ^ (1 - s) = 2 * 2 ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    have h3 : ((2 : ℂ) * Real.pi) ^ (-s) = 2 ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num)
        Real.pi_pos.le (-s)
      simpa using this
    rw [h2, h3]
    ring
