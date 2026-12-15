import OMAStatements.S_mo_264370

namespace OMA.P_mo_264370
open Matrix OMA.S_mo_264370

section
variable {A : Type} [Ring A] [Algebra ℂ A]

lemma tr_cl {n m k : Type} [Fintype n] (X : Matrix k n ℂ) (Y : Matrix n m A) :
    (X.map (algebraMap ℂ A) * Y)ᵀ = Yᵀ * Xᵀ.map (algebraMap ℂ A) := by
  ext i j; simp [Matrix.mul_apply, Algebra.commutes]

lemma tr_cr {n m k : Type} [Fintype n] (X : Matrix n k ℂ) (Y : Matrix m n A) :
    (Y * X.map (algebraMap ℂ A))ᵀ = Xᵀ.map (algebraMap ℂ A) * Yᵀ := by
  ext i j; simp [Matrix.mul_apply, Algebra.commutes]

lemma memR {m n k : Type} [Fintype n] (S : Submodule ℂ A) (b : Matrix m n A) (Y : Matrix n k ℂ)
    (h : ∀ i j, b i j ∈ S) : ∀ i j, (b * Y.map (algebraMap ℂ A)) i j ∈ S := by
  intro i j
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Matrix.map_apply, ← Algebra.commutes, ← Algebra.smul_def]
  exact S.smul_mem _ (h i l)

lemma memL {m n k : Type} [Fintype n] (S : Submodule ℂ A) (b : Matrix n m A) (Y : Matrix k n ℂ)
    (h : ∀ i j, b i j ∈ S) : ∀ i j, (Y.map (algebraMap ℂ A) * b) i j ∈ S := by
  intro i j
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Matrix.map_apply, ← Algebra.smul_def]
  exact S.smul_mem _ (h l j)

lemma conj_eq {E O : Type} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]
    (X Y : Matrix O O ℂ) (M : Matrix (E ⊕ O) (E ⊕ O) A) :
    Matrix.fromBlocks 1 0 0 (X.map (algebraMap ℂ A)) * M *
      Matrix.fromBlocks 1 0 0 (Y.map (algebraMap ℂ A)) =
    Matrix.fromBlocks M.toBlocks₁₁ (M.toBlocks₁₂ * Y.map (algebraMap ℂ A))
      (X.map (algebraMap ℂ A) * M.toBlocks₂₁)
      (X.map (algebraMap ℂ A) * M.toBlocks₂₂ * Y.map (algebraMap ℂ A)) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  simp [Matrix.fromBlocks_multiply]

lemma super_conj {E O : Type} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]
    (𝒜 : ZMod 2 → Submodule ℂ A) (X Y : Matrix O O ℂ) (M : Matrix (E ⊕ O) (E ⊕ O) A)
    (h : IsSuperMat 𝒜 M) :
    IsSuperMat 𝒜 (Matrix.fromBlocks 1 0 0 (X.map (algebraMap ℂ A)) * M *
      Matrix.fromBlocks 1 0 0 (Y.map (algebraMap ℂ A))) := by
  rw [conj_eq]
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; exact h1 i j
  · intro i j; simpa using memR _ M.toBlocks₁₂ Y (fun i j => h2 i j) i j
  · intro i j; simpa using memL _ M.toBlocks₂₁ X (fun i j => h3 i j) i j
  · intro i j
    simpa using memR _ _ Y (memL _ M.toBlocks₂₂ X (fun i j => h4 i j)) i j

lemma stT_conj {E O : Type} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]
    (X Y : Matrix O O ℂ) (M : Matrix (E ⊕ O) (E ⊕ O) A) :
    stT (Matrix.fromBlocks 1 0 0 (X.map (algebraMap ℂ A)) * M *
      Matrix.fromBlocks 1 0 0 (Y.map (algebraMap ℂ A))) =
    Matrix.fromBlocks 1 0 0 (Yᵀ.map (algebraMap ℂ A)) * stT M *
      Matrix.fromBlocks 1 0 0 (Xᵀ.map (algebraMap ℂ A)) := by
  rw [conj_eq]
  conv_rhs => rw [stT, ← Matrix.fromBlocks_toBlocks M]
  simp [stT, Matrix.fromBlocks_multiply, tr_cl, tr_cr, Matrix.mul_assoc]

lemma key {E O : Type} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]
    (Q : Matrix E E ℂ) (S R R' : Matrix O O ℂ) (h1 : R' * R = 1) (h2 : R * R' = 1)
    (hS : Rᵀ * R = S) (𝒜 : ZMod 2 → Submodule ℂ A) (M : Matrix (E ⊕ O) (E ⊕ O) A) :
    InOSP 𝒜 (Matrix.fromBlocks Q 0 0 1) M ↔
      InOSP 𝒜 (Matrix.fromBlocks Q 0 0 S)
        (Matrix.fromBlocks 1 0 0 (R'.map (algebraMap ℂ A)) * M *
          Matrix.fromBlocks 1 0 0 (R.map (algebraMap ℂ A))) := by
  set φ := algebraMap ℂ A
  have e1 : R'.map φ * R.map φ = 1 := by rw [← Matrix.map_mul, h1]; simp
  have e2 : R.map φ * R'.map φ = 1 := by rw [← Matrix.map_mul, h2]; simp
  have t1 : Rᵀ.map φ * R'ᵀ.map φ = 1 := by
    rw [← Matrix.map_mul, ← Matrix.transpose_mul, h1]; simp
  set D : Matrix (E ⊕ O) (E ⊕ O) A := Matrix.fromBlocks 1 0 0 (R.map φ)
  set D' : Matrix (E ⊕ O) (E ⊕ O) A := Matrix.fromBlocks 1 0 0 (R'.map φ)
  set Dt : Matrix (E ⊕ O) (E ⊕ O) A := Matrix.fromBlocks 1 0 0 (Rᵀ.map φ)
  set Dt' : Matrix (E ⊕ O) (E ⊕ O) A := Matrix.fromBlocks 1 0 0 (R'ᵀ.map φ)
  have dd : D * D' = 1 := by simp [D, D', Matrix.fromBlocks_multiply, e2]
  have dd' : D' * D = 1 := by simp [D, D', Matrix.fromBlocks_multiply, e1]
  have tt : Dt' * Dt = 1 := by
    have : R'ᵀ.map φ * Rᵀ.map φ = 1 := by
      rw [← Matrix.map_mul, ← Matrix.transpose_mul, h2]; simp
    simp [Dt, Dt', Matrix.fromBlocks_multiply, this]
  have tt' : Dt * Dt' = 1 := by simp [Dt, Dt', Matrix.fromBlocks_multiply, t1]
  have hH : (Matrix.fromBlocks Q 0 0 S).map φ = Dt * (Matrix.fromBlocks Q 0 0 1).map φ * D := by
    simp [Dt, D, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, ← hS, Matrix.map_mul]
  have hst : stT (D' * M * D) = Dt * stT M * Dt' := stT_conj R' R M
  have expand : stT (D' * M * D) * (Matrix.fromBlocks Q 0 0 S).map φ * (D' * M * D) =
      Dt * (stT M * (Matrix.fromBlocks Q 0 0 1).map φ * M) * D := by
    rw [hst, hH]
    calc Dt * stT M * Dt' * (Dt * (Matrix.fromBlocks Q 0 0 1).map φ * D) * (D' * M * D)
        = Dt * stT M * (Dt' * Dt) * (Matrix.fromBlocks Q 0 0 1).map φ * (D * D') * M * D := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [tt, dd]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have unitD : IsUnit (R.map φ) := ⟨⟨R.map φ, R'.map φ, e2, e1⟩, rfl⟩
  have unitD' : IsUnit (R'.map φ) := ⟨⟨R'.map φ, R.map φ, e1, e2⟩, rfl⟩
  unfold InOSP
  rw [expand, hH]
  constructor
  · rintro ⟨hs, u1, u2, he⟩
    refine ⟨super_conj 𝒜 R' R M hs, ?_, ?_, by rw [he]⟩
    · rw [conj_eq]; simpa using u1
    · rw [conj_eq]; simpa using (unitD'.mul u2).mul unitD
  · rintro ⟨hs, u1, u2, he⟩
    have hM : M = D * (D' * M * D) * D' := by
      simp only [← Matrix.mul_assoc, dd, Matrix.one_mul]; rw [Matrix.mul_assoc, dd, Matrix.mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hM]; exact super_conj 𝒜 R R' _ hs
    · rw [conj_eq] at u1; simpa using u1
    · rw [conj_eq, Matrix.toBlocks_fromBlocks₂₂] at u2
      have := (unitD.mul (u2 : IsUnit _)).mul unitD'
      have e : R.map φ * (R'.map φ * M.toBlocks₂₂ * R.map φ) * R'.map φ = M.toBlocks₂₂ := by
        simp only [← Matrix.mul_assoc, e2, Matrix.one_mul]
        rw [Matrix.mul_assoc, e2, Matrix.mul_one]
      rwa [e] at this
    · have := congrArg (fun X => Dt' * X * D') he
      calc stT M * (Matrix.fromBlocks Q 0 0 1).map φ * M
          = (Dt' * Dt) * (stT M * (Matrix.fromBlocks Q 0 0 1).map φ * M) * (D * D') := by
            rw [tt, dd, Matrix.one_mul, Matrix.mul_one]
        _ = Dt' * (Dt * (stT M * (Matrix.fromBlocks Q 0 0 1).map φ * M) * D) * D' := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [this]
            calc Dt' * (Dt * (Matrix.fromBlocks Q 0 0 1).map φ * D) * D'
                = (Dt' * Dt) * (Matrix.fromBlocks Q 0 0 1).map φ * (D * D') := by
                  simp only [Matrix.mul_assoc]
              _ = _ := by rw [tt, dd, Matrix.one_mul, Matrix.mul_one]
end

noncomputable def Re (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks ((1 : ℂ) • 1) ((1/2 : ℂ) • 1) (Complex.I • 1) ((-Complex.I/2) • 1)
noncomputable def Re' (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks ((1/2 : ℂ) • 1) ((-Complex.I/2) • 1) ((1 : ℂ) • 1) (Complex.I • 1)

lemma s1 {m : ℕ} (a : ℂ) (h : a = 1) : a • (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by simp [h]
lemma s0 {m : ℕ} (a : ℂ) (h : a = 0) : a • (1 : Matrix (Fin m) (Fin m) ℂ) = 0 := by simp [h]

lemma re1 (m : ℕ) : Re' m * Re m = 1 := by
  rw [Re, Re', Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
  congr 1 <;>
  first
  | (apply s1; apply Complex.ext <;> simp <;> norm_num)
  | (apply s0; apply Complex.ext <;> simp <;> norm_num)

lemma re2 (m : ℕ) : Re m * Re' m = 1 := by
  rw [Re, Re', Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
  congr 1 <;>
  first
  | (apply s1; apply Complex.ext <;> simp <;> norm_num)
  | (apply s0; apply Complex.ext <;> simp <;> norm_num)

lemma re3 (m : ℕ) : (Re m)ᵀ * Re m = Jeven m := by
  rw [Re, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Jeven]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, ← add_smul]
  congr 1 <;>
  first
  | (apply s1; apply Complex.ext <;> simp <;> norm_num)
  | (apply s0; apply Complex.ext <;> simp <;> norm_num)

noncomputable def Ro (m : ℕ) : Matrix ((Fin m ⊕ Fin m) ⊕ Unit) ((Fin m ⊕ Fin m) ⊕ Unit) ℂ :=
  Matrix.fromBlocks (Re m) 0 0 1
noncomputable def Ro' (m : ℕ) : Matrix ((Fin m ⊕ Fin m) ⊕ Unit) ((Fin m ⊕ Fin m) ⊕ Unit) ℂ :=
  Matrix.fromBlocks (Re' m) 0 0 1

end OMA.P_mo_264370

open OMA.P_mo_264370 in
/-- Conjugating by diag(1, R) with R^T R equal to the split form carries one OSP group onto the other. -/
theorem OMA.solution : type_of% @OMA.S_mo_264370.main := by
  intro p m
  constructor
  · refine ⟨Re m, Re' m, re1 m, re2 m, fun A _ _ 𝒜 _ _ M => ?_⟩
    exact key (OMA.S_mo_264370.Qs p) _ _ _ (re1 m) (re2 m) (re3 m) 𝒜 M
  · refine ⟨Ro m, Ro' m, ?_, ?_, fun A _ _ 𝒜 _ _ M => ?_⟩
    · simp [Ro, Ro', Matrix.fromBlocks_multiply, re1, ← Matrix.fromBlocks_one]
    · simp [Ro, Ro', Matrix.fromBlocks_multiply, re2, ← Matrix.fromBlocks_one]
    · refine key (OMA.S_mo_264370.Qs p) _ _ _ ?_ ?_ ?_ 𝒜 M
      · simp [Ro, Ro', Matrix.fromBlocks_multiply, re1, ← Matrix.fromBlocks_one]
      · simp [Ro, Ro', Matrix.fromBlocks_multiply, re2, ← Matrix.fromBlocks_one]
      · simp [Ro, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, re3, OMA.S_mo_264370.Jodd]
