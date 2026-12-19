import OMAStatements.S_mo_294681
namespace OMA.P_mo_294681
open OMA.S_mo_294681 MvPolynomial

noncomputable def τ : Plane →ₐ[K] Plane := aeval ![X 0, X 1 + X 0 ^ 2]

theorem two_eq : (2 : Plane) = 0 := by
  have := CharP.cast_eq_zero Plane 2
  simpa using this

theorem ττ : τ.comp τ = AlgHom.id K Plane := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [τ]
  · simp [τ]
    rw [add_assoc, ← two_mul, two_eq, zero_mul, add_zero]

noncomputable def σ : Plane ≃ₐ[K] Plane := AlgEquiv.ofAlgHom τ τ ττ ττ

theorem σσ : σ * σ = 1 := by
  apply AlgEquiv.ext
  intro a
  exact congrArg (fun φ : Plane →ₐ[K] Plane => φ a) ττ

noncomputable def ρ : G →* (Plane ≃ₐ[K] Plane) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else σ
  map_one' := by simp
  map_mul' a b := by
    have key : ∀ a' b' : ZMod 2, (if a' + b' = 0 then (1 : Plane ≃ₐ[K] Plane) else σ) =
        (if a' = 0 then 1 else σ) * (if b' = 0 then 1 else σ) := by
      intro a' b'
      have h1 : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x + y = 0 := by decide
      rcases eq_or_ne a' 0 with ha | ha <;> rcases eq_or_ne b' 0 with hb | hb
      · subst ha hb; simp
      · subst ha; simp [hb]
      · subst hb; simp [ha]
      · simp [h1 a' b' ha hb, ha, hb, σσ]
    exact key a.toAdd b.toAdd

theorem ρ1 : ρ (Multiplicative.ofAdd 1) = σ := by
  simp [ρ]

theorem fixed_le {S : Type} [CommRing S] [Algebra K S] (φ : Plane →ₐ[K] S)
    (h : φ.comp τ = φ) : fixedIdeal σ ≤ RingHom.ker φ := by
  rw [fixedIdeal, Ideal.span_le]
  rintro _ ⟨a, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub]
  have := congrArg (fun ψ : Plane →ₐ[K] S => ψ a) h
  simp only [AlgHom.comp_apply] at this
  rw [sub_eq_zero]
  exact this

theorem x2_mem : (X 0 : Plane) ^ 2 ∈ fixedIdeal σ := by
  have : (X 0 : Plane) ^ 2 = σ (X 1) - X 1 := by
    simp [σ, τ]
  rw [this]
  exact Ideal.subset_span ⟨_, rfl⟩

noncomputable def δ : Plane →ₐ[K] DualNumber K := aeval ![DualNumber.eps, 0]

theorem δτ : δ.comp τ = δ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [τ, δ]
  · simp [τ, δ, pow_two]

theorem notReduced : ¬ IsReduced (fixedRing σ) := by
  intro hr
  let ψ : fixedRing σ →ₐ[K] DualNumber K := Ideal.Quotient.liftₐ _ δ (fixed_le δ δτ)
  let x : fixedRing σ := Ideal.Quotient.mk _ (X 0)
  have hx : x ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact x2_mem
  have hx0 : x = 0 := IsReduced.eq_zero x ⟨2, hx⟩
  have : ψ x = DualNumber.eps := by
    change δ (X 0) = _
    simp [δ]
  rw [hx0, map_zero] at this
  have h2 := congrArg TrivSqZeroExt.snd this
  simp at h2

theorem notSmooth : ¬ Algebra.FormallySmooth K (fixedRing σ) := by
  intro hs
  let B := AdjoinRoot (Polynomial.X ^ 3 : Polynomial K)
  let r : B := AdjoinRoot.root _
  have r2 : r ^ 2 = AdjoinRoot.mk _ (Polynomial.X ^ 2) := by
    rw [map_pow, AdjoinRoot.mk_X]
  have r3 : r ^ 3 = 0 := by
    show (AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial K)) ^ 3 = 0
    rw [← AdjoinRoot.mk_X, ← map_pow]
    exact AdjoinRoot.mk_self
  let I : Ideal B := Ideal.span {r ^ 2}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
    rw [show (r ^ 2) ^ 2 = r ^ 3 * r by ring, r3, zero_mul]
  let g0 : Plane →ₐ[K] B ⧸ I := aeval ![Ideal.Quotient.mk I r, 0]
  have hmr : (Ideal.Quotient.mk I r) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have g0τ : g0.comp τ = g0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [τ, g0]
    · simp [τ, g0, hmr]
  let g : fixedRing σ →ₐ[K] B ⧸ I := Ideal.Quotient.liftₐ _ g0 (fixed_le g0 g0τ)
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.comp_surjective K (fixedRing σ) I hI g
  let x : fixedRing σ := Ideal.Quotient.mk _ (X 0)
  have hx : x ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact x2_mem
  have hu2 : (f x) ^ 2 = 0 := by rw [← map_pow, hx, map_zero]
  have hmk : Ideal.Quotient.mk I (f x) = Ideal.Quotient.mk I r := by
    have := congrArg (fun φ : fixedRing σ →ₐ[K] B ⧸ I => φ x) hf
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    rw [this]
    change g0 (X 0) = _
    simp [g0]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hmk
  obtain ⟨c, hc⟩ := hmk
  have hr2 : r ^ 2 = 0 := by
    linear_combination hu2 - (2 * c + c ^ 2 * r) * r3 + (f x + r + c * r ^ 2) * hc
  rw [r2, AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff] at hr2
  have := hr2 2 (by norm_num)
  simp at this

end OMA.P_mo_294681

/-- The involution (x,y) ↦ (x, y+x²) has fixed ring K[x,y]/(x²); x is a nonzero nilpotent (map to dual numbers), and the identity of the fixed ring does not lift along K[t]/(t³) → K[t]/(t²), so it is not formally smooth. -/
theorem OMA.solution : type_of% @OMA.S_mo_294681.main := by
  open OMA.S_mo_294681 MvPolynomial in
  refine ⟨OMA.P_mo_294681.ρ, ?_, ?_, (by constructor <;> infer_instance), inferInstance, ?_, ?_⟩
  · rw [OMA.P_mo_294681.ρ1]; simp [OMA.P_mo_294681.σ, OMA.P_mo_294681.τ]
  · rw [OMA.P_mo_294681.ρ1]; simp [OMA.P_mo_294681.σ, OMA.P_mo_294681.τ]
  · rw [OMA.P_mo_294681.ρ1]
    intro hs
    exact OMA.P_mo_294681.notSmooth hs.formallySmooth
  · rw [OMA.P_mo_294681.ρ1]
    exact OMA.P_mo_294681.notReduced
