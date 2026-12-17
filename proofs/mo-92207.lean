import OMAStatements.S_mo_92207

namespace OMA.P_mo_92207
open OMA.S_mo_92207

lemma g_one (m N : ℕ) : gamma0Mem m N 1 := by
  intro j hj
  simp [Ne.symm hj]

lemma g_mul (m N : ℕ) (A B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ)
    (hA : gamma0Mem m N A) (hB : gamma0Mem m N B) : gamma0Mem m N (A * B) := by
  intro j hj
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  by_cases hk : k = Fin.last m
  · subst hk; exact Dvd.dvd.mul_left (hB j hj) _
  · exact Dvd.dvd.mul_right (hA k hk) _

lemma g_inv (m N : ℕ) (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ)
    (hA : gamma0Mem m N A) : gamma0Mem m N A⁻¹ := by
  intro j hj
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hz : ∀ k, k ≠ Fin.last m → ((A.1 (Fin.last m) k : ℤ) : ZMod N) = 0 := fun k hk =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hA k hk)
  -- unit
  have hdet := Matrix.det_succ_row (A.1.map (Int.cast : ℤ → ZMod N)) (Fin.last m)
  have h1 : (A.1.map (Int.cast : ℤ → ZMod N)).det = 1 := by
    have := (Int.castRingHom (ZMod N)).map_det A.1
    rw [A.2] at this
    simpa using this.symm
  rw [h1, Fin.sum_univ_castSucc] at hdet
  simp only [Matrix.map_apply, hz _ (Fin.castSucc_lt_last _).ne, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add] at hdet
  have hu : IsUnit ((A.1 (Fin.last m) (Fin.last m) : ℤ) : ZMod N) := by
    apply isUnit_of_dvd_one
    rw [hdet]
    exact (dvd_mul_left _ _).mul_right _
  have hrow : (A * A⁻¹).1 (Fin.last m) j = 0 := by
    rw [mul_inv_cancel]; simp [Ne.symm hj]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_castSucc] at hrow
  have hrow' := congrArg (Int.cast : ℤ → ZMod N) hrow
  push_cast at hrow'
  simp only [hz _ (Fin.castSucc_lt_last _).ne, zero_mul, Finset.sum_const_zero, zero_add] at hrow'
  exact (hu.mul_right_eq_zero).1 hrow'

variable {m : ℕ} {F : Type} [Field F]

lemma c_mul (g h : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    contragredientGL m F (g * h) = contragredientGL m F g * contragredientGL m F h := by
  ext1
  change ((g * h)⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) F).val.transpose = _
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
  rfl

lemma c_c (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    contragredientGL m F (contragredientGL m F g) = g := by
  ext1
  change g.val.transpose.transpose = _
  simp

lemma c_inv (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    contragredientGL m F g⁻¹ = (contragredientGL m F g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← c_mul, inv_mul_cancel]
  ext1; change Matrix.transpose (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = 1; simp

lemma c_D (N : ℕ) (hN : (N : F) ≠ 0) :
    contragredientGL m F (atkinLehnerDiagGL m N F hN) = (atkinLehnerDiagGL m N F hN)⁻¹ := by
  ext1
  change (atkinLehnerDiagInv m N F).transpose = atkinLehnerDiagInv m N F
  simp [atkinLehnerDiagInv]

lemma theta_mul (N : ℕ) (hN : (N : F) ≠ 0) (g h : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    atkinLehnerConj m N F hN (g * h) = atkinLehnerConj m N F hN g * atkinLehnerConj m N F hN h := by
  simp only [atkinLehnerConj, c_mul]; group

lemma theta_theta (N : ℕ) (hN : (N : F) ≠ 0) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    atkinLehnerConj m N F hN (atkinLehnerConj m N F hN g) = g := by
  simp only [atkinLehnerConj, c_mul, c_inv, c_D, c_c]; group

lemma D_c (N : ℕ) (hN : (N : F) ≠ 0) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    atkinLehnerDiagGL m N F hN * contragredientGL m F g =
      atkinLehnerConj m N F hN g * atkinLehnerDiagGL m N F hN := by
  simp [atkinLehnerConj]

lemma sl_inj (A B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) [CharZero F]
    (h : slIntToGL m F A = slIntToGL m F B) : A = B := by
  ext i j
  have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (m + 1)) F => g.val i j) h
  simpa [slIntToGL] using this

lemma theta_val (N : ℕ) (hN : (N : F) ≠ 0) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) (i j) :
    (atkinLehnerConj m N F hN g).val i j =
      (if i = Fin.last m then (N : F) else 1) * g.inv j i *
        (if j = Fin.last m then (N : F)⁻¹ else 1) := by
  change (atkinLehnerDiag m N F * g.inv.transpose * atkinLehnerDiagInv m N F) i j = _
  simp [atkinLehnerDiag, atkinLehnerDiagInv, Matrix.diagonal_mul, Matrix.mul_diagonal]

lemma exists_theta [CharZero F] (N : ℕ) (_hN0 : 0 < N) (hN : (N : F) ≠ 0)
    (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) (hA : gamma0Mem m N A) :
    ∃ B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
      gamma0Mem m N B ∧ slIntToGL m F B = atkinLehnerConj m N F hN (slIntToGL m F A) := by
  have hI := g_inv m N A hA
  let d : Fin (m + 1) → ℤ := fun i => if i = Fin.last m then (N : ℤ) else 1
  let Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun i j => d i * (A⁻¹).1 j i / d j
  have hdiv : ∀ i j, d j ∣ d i * (A⁻¹).1 j i := by
    intro i j
    by_cases hj : j = Fin.last m
    · by_cases hi : i = Fin.last m
      · subst hi hj; exact dvd_mul_right _ _
      · simp only [d, hj, if_true, hi, if_false, one_mul]; subst hj; exact hI i hi
    · simp [d, hj]
  have hdF : ∀ j, ((d j : ℤ) : F) ≠ 0 := by
    intro j; by_cases hj : j = Fin.last m <;> simp [d, hj, hN]
  have hmap : ∀ i j, ((Bm i j : ℤ) : F) = (slIntToGL m F A |> atkinLehnerConj m N F hN).val i j := by
    intro i j
    rw [theta_val]
    simp only [Bm]
    rw [Int.cast_div (hdiv i j) (hdF j)]
    change _ = _ * ((A⁻¹).1 j i : F) * _
    by_cases hi : i = Fin.last m <;> by_cases hj : j = Fin.last m <;> simp [d, hi, hj, div_eq_mul_inv]
  have hdetB : Bm.det = 1 := by
    apply Int.cast_injective (α := F)
    have h1 : ((Bm.det : ℤ) : F) = (Bm.map (Int.cast : ℤ → F)).det := (Int.castRingHom F).map_det Bm
    have h2 : Bm.map (Int.cast : ℤ → F) = (atkinLehnerConj m N F hN (slIntToGL m F A)).val := by
      ext i j; exact hmap i j
    rw [h1, h2]
    change (atkinLehnerConj m N F hN (slIntToGL m F A)).val.det = _
    have e : (Matrix.GeneralLinearGroup.det (atkinLehnerConj m N F hN (slIntToGL m F A)) : F) =
        (Matrix.GeneralLinearGroup.det (contragredientGL m F (slIntToGL m F A)) : F) := by
      simp only [atkinLehnerConj, map_mul, map_inv]
      rw [mul_comm (Matrix.GeneralLinearGroup.det _), mul_assoc, mul_inv_cancel, mul_one]
    rw [Matrix.GeneralLinearGroup.val_det_apply] at e
    rw [e, Matrix.GeneralLinearGroup.val_det_apply]
    change ((A⁻¹).1.map (Int.cast : ℤ → F)).transpose.det = _
    rw [Matrix.det_transpose]
    have h3 := (Int.castRingHom F).map_det (A⁻¹).1
    rw [(A⁻¹).2] at h3
    simpa using h3.symm
  refine ⟨⟨Bm, hdetB⟩, ?_, ?_⟩
  · intro j hj
    change (N : ℤ) ∣ d (Fin.last m) * (A⁻¹).1 j (Fin.last m) / d j
    simp [d, hj]
  · ext i j
    exact hmap i j

lemma c_orth (k : Matrix.GeneralLinearGroup (Fin (m + 1)) F) (hk : k.val.transpose * k.val = 1) :
    contragredientGL m F k = k := by
  ext1
  change (k⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) F).val.transpose = k.val
  rw [Units.inv_eq_of_mul_eq_one_left hk, Matrix.transpose_transpose]

lemma c_scalar (c : Fˣ) : contragredientGL m F (scalarGL m F c) = scalarGL m F c⁻¹ := by
  ext1
  change (Matrix.scalar (Fin (m + 1)) ((c⁻¹ : Fˣ) : F)).transpose =
    Matrix.scalar (Fin (m + 1)) ((c⁻¹ : Fˣ) : F)
  simp [Matrix.scalar_apply]

lemma scalar_comm (c : Fˣ) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    g * scalarGL m F c = scalarGL m F c * g := by
  ext1
  change g.val * Matrix.scalar (Fin (m + 1)) (c : F) = Matrix.scalar (Fin (m + 1)) (c : F) * g.val
  exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq.symm

lemma theta_trace (N : ℕ) (hN : (N : F) ≠ 0) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    (atkinLehnerConj m N F hN g).val.trace = g.inv.trace := by
  change (atkinLehnerDiag m N F * g.inv.transpose * atkinLehnerDiagInv m N F).trace = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have : atkinLehnerDiagInv m N F * atkinLehnerDiag m N F = 1 := by
    rw [atkinLehnerDiag, atkinLehnerDiagInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; by_cases hi : i = Fin.last m <;> simp [hi, hN]
  rw [this, Matrix.one_mul, Matrix.trace_transpose]

lemma htr (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :
    (M.map (Int.cast : ℤ → F)).trace = ((M.trace : ℤ) : F) := by
  simp [Matrix.trace]

def tv {n : ℕ} (i j : Fin n) (h : i ≠ j) (c : ℤ) : Matrix.SpecialLinearGroup (Fin n) ℤ :=
  ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j h c⟩

lemma tv_val {n : ℕ} (i j : Fin n) (h : i ≠ j) (c : ℤ) :
    ((tv i j h c : Matrix.SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      1 + Matrix.single i j c := rfl

lemma tv_cancel {n : ℕ} (i j : Fin n) (h : i ≠ j) (c : ℤ) : tv i j h c * tv i j h (-c) = 1 := by
  apply Subtype.ext
  show Matrix.transvection i j c * Matrix.transvection i j (-c) = 1
  rw [Matrix.transvection_mul_transvection_same i j h, add_neg_cancel, Matrix.transvection_zero]

lemma tv_cancel' {n : ℕ} (i j : Fin n) (h : i ≠ j) (c : ℤ) (x : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    tv i j h c * (tv i j h (-c) * x) = x := by
  rw [← mul_assoc, tv_cancel, one_mul]

end OMA.P_mo_92207

/-- Gamma_0 closure via a unit argument in ZMod N; Theta_N via the contragredient hom; explicit transvection witness for part 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_92207.main := by
  open OMA.S_mo_92207 OMA.P_mo_92207 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m N hN0
    refine ⟨g_one m N, g_mul m N, g_inv m N, ?_⟩
    intro F _ _ hN
    refine ⟨theta_mul N hN, theta_theta N hN, ?_⟩
    intro A hA
    obtain ⟨B, hB, hBe⟩ := exists_theta N hN0 hN A hA
    refine ⟨B, ⟨hB, hBe⟩, ?_⟩
    rintro B' ⟨_, hB'⟩
    exact sl_inj (F := F) B' B (hB'.trans hBe.symm)
  · intro m N hN0 F _ _ V _ _ hN
    have hWW : ∀ f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V,
        atkinLehnerOp m N F hN V (atkinLehnerOp m N F hN V f) = f := by
      intro f; funext g
      simp only [atkinLehnerOp]
      rw [c_mul, c_D, c_c]; simp
    have hL : ∀ f, IsLeftGamma0Inv m N F V f → IsLeftGamma0Inv m N F V (atkinLehnerOp m N F hN V f) := by
      intro f hf γ hγ g
      simp only [atkinLehnerOp]
      rw [c_mul, ← mul_assoc, D_c]
      obtain ⟨B, hB, hBe⟩ := exists_theta N hN0 hN γ hγ
      rw [← hBe, mul_assoc]
      exact hf B hB _
    have hO : ∀ f, IsRightOrthInv m F V f → IsRightOrthInv m F V (atkinLehnerOp m N F hN V f) := by
      intro f hf g k hk
      simp only [atkinLehnerOp]
      rw [c_mul, c_orth k hk, ← mul_assoc]
      exact hf _ k hk
    refine ⟨hWW, hL, hO, ?_, ?_⟩
    · intro f χ hf c g
      simp only [atkinLehnerOp]
      rw [c_mul, c_scalar, ← mul_assoc, scalar_comm, mul_assoc]
      exact hf c⁻¹ _
    · intro f hf ho
      have hWf := hL f hf
      have hWo := hO f ho
      refine ⟨fun g => (1 / 2 : ℚ) • (f g + atkinLehnerOp m N F hN V f g),
        fun g => (1 / 2 : ℚ) • (f g - atkinLehnerOp m N F hN V f g), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro γ hγ g; simp only [hf γ hγ g, hWf γ hγ g]
      · intro g k hk; simp only [ho g k hk, hWo g k hk]
      · intro γ hγ g; simp only [hf γ hγ g, hWf γ hγ g]
      · intro g k hk; simp only [ho g k hk, hWo g k hk]
      · funext g
        have := congrFun (hWW f) g
        simp only [atkinLehnerOp] at this ⊢
        rw [this, add_comm]
      · funext g
        have := congrFun (hWW f) g
        simp only [atkinLehnerOp] at this ⊢
        rw [this, Pi.neg_apply, ← smul_neg, neg_sub]
      · funext g
        simp only [Pi.add_apply]
        module
  · intro N hN0 F _ _ V hN
    have key : ∀ g : Matrix.GeneralLinearGroup (Fin 2) F, g.val.det = 1 →
        atkinLehnerConj 1 N F hN g = frickeGL2 N F hN * g * (frickeGL2 N F hN)⁻¹ := by
      intro g hg
      have hinv : g.inv = g.val.adjugate :=
        Units.inv_eq_of_mul_eq_one_left (by rw [Matrix.adjugate_mul, hg, one_smul])
      ext i j
      rw [theta_val, hinv, Matrix.adjugate_fin_two]
      change _ = ((frickeGL2 N F hN).val * g.val * (frickeGL2 N F hN).inv) i j
      fin_cases i <;> fin_cases j <;>
        simp [frickeGL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring
    refine ⟨key, ?_⟩
    intro f hf g hg
    simp only [atkinLehnerOp]
    rw [D_c, key g hg, mul_assoc (frickeGL2 N F hN * g)]
    apply hf
    change ((frickeGL2 N F hN).inv * atkinLehnerDiag 1 N F).transpose *
      ((frickeGL2 N F hN).inv * atkinLehnerDiag 1 N F) = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frickeGL2, atkinLehnerDiag, Matrix.mul_apply, Fin.sum_univ_two, hN, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]
  · intro m N hm hN0 F _ _ hN
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    set a0 : Fin (k + 2 + 1) := ⟨0, by omega⟩ with ha0
    set a1 : Fin (k + 2 + 1) := ⟨1, by omega⟩ with ha1
    set l : Fin (k + 2 + 1) := Fin.last (k + 2) with hl
    have h01 : a0 ≠ a1 := by simp [a0, a1]
    have h0l : a0 ≠ l := by simp [a0, l, Fin.ext_iff]
    have h1l : a1 ≠ l := by simp [a1, l, Fin.ext_iff]
    set A := tv l a0 h0l.symm N * tv a1 l h1l 1 * tv a0 a1 h01 1 with hAdef
    have hAinv : A⁻¹ = tv a0 a1 h01 (-1) * tv a1 l h1l (-1) * tv l a0 h0l.symm (-N) := by
      apply inv_eq_of_mul_eq_one_right
      simp only [hAdef, mul_assoc]
      rw [tv_cancel', tv_cancel', tv_cancel]
    have hgA : gamma0Mem (k + 2) N A := by
      intro j hj
      simp only [hAdef, Matrix.SpecialLinearGroup.coe_mul, tv_val, add_mul,
        mul_add, one_mul, mul_one]
      by_cases j0 : j = a0
      · subst j0
        simp [← hl, h01, h0l, h1l, h01.symm, h0l.symm]
      by_cases j1 : j = a1
      · subst j1
        simp [← hl, h01, h0l, h1l, h01.symm, h0l.symm, h1l.symm]
      have hlj : l ≠ j := by rw [hl]; exact Ne.symm hj
      simp [hlj, ← hl, Ne.symm j0, Ne.symm j1, j0, j1]
    have htrA : A.1.trace = ((k + 2 + 1 : ℕ) : ℤ) := by
      simp only [hAdef, Matrix.SpecialLinearGroup.coe_mul, tv_val, add_mul,
        mul_add, one_mul, mul_one, Matrix.trace_add, Matrix.trace_one]
      simp [h01, h0l, h1l, h01.symm, h0l.symm, h1l.symm, Matrix.trace_single_eq_of_ne]
    have htrI : (A⁻¹).1.trace = ((k + 2 + 1 : ℕ) : ℤ) - N := by
      rw [hAinv]
      simp only [Matrix.SpecialLinearGroup.coe_mul, tv_val, add_mul,
        mul_add, one_mul, mul_one, Matrix.trace_add, Matrix.trace_one]
      simp [h01, h0l, h1l, h01.symm, h0l.symm, h1l.symm, Matrix.trace_single_eq_of_ne]
      ring
    have hTA : (slIntToGL (k + 2) F A).val.trace = ((k + 2 + 1 : ℕ) : F) := by
      change (A.1.map (Int.cast : ℤ → F)).trace = _
      rw [htr, htrA]; push_cast; ring
    have hTT : (atkinLehnerConj (k + 2) N F hN (slIntToGL (k + 2) F A)).val.trace =
        ((k + 2 + 1 : ℕ) : F) - N := by
      rw [theta_trace]
      change ((A⁻¹).1.map (Int.cast : ℤ → F)).trace = _
      rw [htr, htrI]; push_cast; ring
    have hne : (atkinLehnerConj (k + 2) N F hN (slIntToGL (k + 2) F A)).val.trace ≠
        (slIntToGL (k + 2) F A).val.trace := by
      rw [hTT, hTA]; intro h; exact hN (sub_eq_self.mp h)
    refine ⟨⟨A, hgA, hTA, hTT, hne⟩, ?_⟩
    rintro ⟨W, hW⟩
    have h1 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (k + 2 + 1)) F => g.val.trace) (hW A hgA)
    have hconj : (W * slIntToGL (k + 2) F A * W⁻¹).val.trace = (slIntToGL (k + 2) F A).val.trace := by
      change (W.val * (slIntToGL (k + 2) F A).val * W.inv).trace = _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, W.inv_val, Matrix.one_mul]
    exact hne (h1.symm.trans hconj)
