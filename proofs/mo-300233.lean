import OMAStatements.S_mo_300233

namespace OMA.P_mo_300233

open Polynomial

/-- The group algebra of `S₂`. -/
abbrev S : Type := MonoidAlgebra ℂ (Equiv.Perm (Fin 2))

/-- The algebra `H₀` for `p = 3`. -/
abbrev H : Type := OMA.S_mo_300233.H0 3

/-- The defining polynomial for `p = 3`. -/
noncomputable abbrev P : ℂ[X] := X ^ 2 - C (((3 : ℕ) : ℂ) - 1) * X - C ((3 : ℕ) : ℂ)

/-- The generator `T_w`. -/
noncomputable abbrev r : H := AdjoinRoot.root P

/-- One half in `H`. -/
noncomputable abbrev c2 : H := algebraMap ℂ H (1 / 2)

/-- The idempotent `(T_w + 1) / 4`. -/
noncomputable abbrev e : H := c2 * c2 * (r + 1)

lemma h2 : 2 * c2 = 1 := by
  have : (2 : H) = algebraMap ℂ H 2 := (map_ofNat _ 2).symm
  rw [this, ← map_mul]
  norm_num

lemma hr : r * r = 2 * r + 3 := by
  have h := AdjoinRoot.mk_self (f := P)
  simp only [P, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, map_natCast,
    map_one] at h
  push_cast at h
  linear_combination h

lemma he : e * e = e := by
  linear_combination c2 ^ 4 * hr + c2 ^ 2 * (r + 1) * (2 * c2 + 1) * h2

/-- The transposition as an element of the group algebra. -/
noncomputable abbrev s : S := MonoidAlgebra.of ℂ (Equiv.Perm (Fin 2)) (Equiv.swap 0 1)

lemma hs : s * s = 1 := by
  unfold s
  rw [← map_mul, Equiv.swap_mul_self, map_one]

/-- The image of `T_w` in the group algebra: `1 + 2 s`. -/
noncomputable abbrev t : S := 1 + 2 * s

lemma ht : t * t = 2 * t + 3 := by
  have h : t * t = 1 + 4 * s + 4 * (s * s) := by
    unfold t
    noncomm_ring
  rw [h, hs]
  unfold t
  rw [mul_one, mul_add, mul_one, ← mul_assoc, add_right_comm, add_right_comm 2 _ 3]
  norm_num

/-- The character-like monoid homomorphism `S₂ → H`. -/
noncomputable def phi : Equiv.Perm (Fin 2) →* H where
  toFun σ := e + (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : H) * (1 - e)
  map_one' := by simp
  map_mul' σ τ := by
    rw [map_mul, Units.val_mul, Int.cast_mul]
    linear_combination
      (-(1 - (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : H) - (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : H)
        + (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : H) * (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : H))) * he

lemma phi_swap : phi (Equiv.swap 0 1) = c2 * (r - 1) := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  show e + (((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤˣ) : ℤ) : H) * (1 - e) = c2 * (r - 1)
  rw [Equiv.Perm.sign_swap hne]
  push_cast
  linear_combination (c2 * r + c2 + 1) * h2

lemma haeval : aeval t P = 0 := by
  have h1 : algebraMap ℂ S (((3 : ℕ) : ℂ) - 1) = 2 := by
    rw [show (((3 : ℕ) : ℂ) - 1) = 2 by norm_num]
    exact map_ofNat _ 2
  have h3 : algebraMap ℂ S ((3 : ℕ) : ℂ) = 3 := by
    rw [map_natCast]
    norm_num
  simp only [P, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  rw [← map_sub (algebraMap ℂ S), h1, h3, pow_two, ht, add_sub_cancel_left, sub_self]

/-- The map `H → ℂ[S₂]` sending `T_w` to `1 + 2 s`. -/
noncomputable def f : H →ₐ[ℂ] S :=
  Ideal.Quotient.liftₐ (Ideal.span {P}) (aeval t) (by
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, haeval, zero_mul])

/-- The map `ℂ[S₂] → H` induced by `phi`. -/
noncomputable def g : S →ₐ[ℂ] H := MonoidAlgebra.lift ℂ H (Equiv.Perm (Fin 2)) phi

lemma f_r : f r = t := by
  have h : f (AdjoinRoot.mk P X) = aeval t X := rfl
  rw [aeval_X] at h
  exact h

lemma g_s : g s = c2 * (r - 1) := by
  unfold g s
  rw [MonoidAlgebra.lift_of, phi_swap]

lemma gf : g.comp f = AlgHom.id ℂ H := by
  apply AdjoinRoot.algHom_ext
  show g (f r) = r
  rw [f_r]
  unfold t
  rw [map_add, map_mul, map_one, map_ofNat, g_s]
  linear_combination (r - 1) * h2

lemma fg : f.comp g = AlgHom.id ℂ S := by
  apply (MonoidAlgebra.lift ℂ S (Equiv.Perm (Fin 2))).symm.injective
  refine MonoidHom.ext fun σ => ?_
  show f (g (MonoidAlgebra.of ℂ _ σ)) = MonoidAlgebra.of ℂ _ σ
  have hσ : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  rcases hσ σ with rfl | rfl
  · rw [map_one, map_one, map_one]
  · show f (g s) = s
    rw [g_s, map_mul, map_sub f r 1, map_one, f_r]
    unfold c2
    rw [AlgHom.commutes]
    unfold t
    rw [add_sub_cancel_left, ← mul_assoc,
      show (2 : S) = algebraMap ℂ S 2 from (map_ofNat _ 2).symm, ← map_mul]
    norm_num

end OMA.P_mo_300233

/-- Disproof: for `p = 3` the polynomial is `(X - 3)(X + 1)`, and `T_w ↦ 1 + 2 s` is an isomorphism onto `ℂ[S₂]` with inverse induced by `s ↦ (T_w - 1) / 2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300233.main) := by
  intro h
  exact (h 3 Nat.prime_three).false
    (AlgEquiv.ofAlgHom OMA.P_mo_300233.f OMA.P_mo_300233.g OMA.P_mo_300233.fg OMA.P_mo_300233.gf)
