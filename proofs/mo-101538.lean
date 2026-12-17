import OMAStatements.S_mo_101538
import Mathlib

namespace OMA.P_mo_101538
open OMA.S_mo_101538 Matrix

theorem finSumInt_eq : ∀ {n : Nat} (f : Fin n → Int), finSumInt f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSumInt_eq]
    rfl

theorem of_matMul {n : Nat} (A B : Mat n Int) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i j; simp [matMul, finSumInt_eq, Matrix.mul_apply]

theorem of_matT {n : Nat} (A : Mat n Int) :
    Matrix.of (matTranspose A) = (Matrix.of A)ᵀ := by
  ext i j; rfl

theorem of_matId (n : Nat) : Matrix.of (matId n) = 1 := by
  ext i j; simp [matId, Matrix.one_apply]

theorem of_matNeg {n : Nat} (A : Mat n Int) : Matrix.of (matNeg A) = - Matrix.of A := by
  ext i j; rfl

theorem of_real {g : Nat} (H : Mat g Int) : Matrix.of (realInvMat H) =
    (fromBlocks 1 (Matrix.of H) 0 (-1)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] <;>
    simp [realInvMat, Matrix.one_apply, Fin.ext_iff]
  all_goals (split_ifs <;> simp)

theorem of_J (g : Nat) : Matrix.of (sympJ g) =
    (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] <;>
    simp [sympJ, Matrix.one_apply, Fin.ext_iff] <;> omega

theorem sub_inj {g : Nat} (A B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm ↔ A = B := by
  constructor
  · intro h
    have := congrArg (fun M => M.submatrix finSumFinEquiv finSumFinEquiv) h
    simpa using this
  · rintro rfl; rfl

theorem neg_sub {g : Nat} (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    -(A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
      (-A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

theorem part1 (g : Nat) (H : Mat g Int) :
      matMul (realInvMat H) (realInvMat H) = matId (g + g) ∧
      (matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) =
        matNeg (sympJ g) ↔ IsSymmetric H) := by
  constructor
  · apply Matrix.of.injective
    rw [of_matMul, of_matId, of_real, submatrix_mul_equiv, fromBlocks_multiply,
      ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one, sub_inj]
    simp
  · rw [← Matrix.of.injective.eq_iff, of_matMul, of_matMul, of_matT, of_matNeg, of_real, of_J,
      transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, neg_sub, sub_inj,
      fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg,
      fromBlocks_inj]
    simp
    rw [← sub_eq_add_neg, sub_eq_zero]
    constructor
    · intro h i j
      have := congrFun (congrFun h i) j
      simpa using this
    · intro h
      ext i j
      exact h i j

theorem part2 (g : Nat) (k : Type) [Field k] (h2 : ((2:Int):k) ≠ 0) :
    (∀ (H : Mat g Int) (Z : ComplexMat g k),
      IsRealPeriodFor H Z ↔ ∀ i j, ((2 : Int) : k) * Z.re i j = (H i j : k)) ∧
    (∀ Z : ComplexMat g k, IsRealPeriodFor (matZero g) Z ↔ IsPurelyImaginary Z) := by
  constructor
  · intro H Z
    unfold IsRealPeriodFor
    refine forall_congr' fun i => forall_congr' fun j => ?_
    push_cast
    constructor <;> intro h <;> linear_combination h
  · intro Z
    unfold IsRealPeriodFor IsPurelyImaginary matZero
    refine forall_congr' fun i => forall_congr' fun j => ?_
    push_cast at h2 ⊢
    constructor
    · intro h
      have : (2:k) * Z.re i j = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2
    · intro h; rw [h]; simp

abbrev F (g : Nat) := (Int.castRingHom (ZMod 2)).mapMatrix (m := Fin g)

theorem even_iff {g : Nat} (X : Mat g Int) : IsEvenMat X ↔ F g (Matrix.of X) = 0 := by
  constructor
  · intro h
    ext i j
    obtain ⟨m, hm⟩ := h i j
    show ((X i j : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hm]
    exact ⟨m, by push_cast; ring⟩
  · intro h i j
    have := congrFun (congrFun h i) j
    change ((X i j : ℤ) : ZMod 2) = 0 at this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    obtain ⟨m, hm⟩ := this
    exact ⟨m, by rw [hm]; push_cast; ring⟩

theorem two_z : (2 : ZMod 2) = 0 := rfl

theorem F_sympAct {g : Nat} (A B H : Mat g Int) :
    F g (Matrix.of (sympAct A B H)) =
      F g (Matrix.of A) * F g (Matrix.of H) * (F g (Matrix.of A))ᵀ := by
  have : Matrix.of (sympAct A B H) = Matrix.of A * Matrix.of H * (Matrix.of A)ᵀ + (2:ℤ) • Matrix.of B := by
    rw [← of_matMul, ← of_matT, ← of_matMul]
    rfl
  rw [this, map_add, map_mul, map_mul]
  have h2 : F g ((2:ℤ) • Matrix.of B) = 0 := by
    ext i j
    simp [two_z]
  rw [h2, add_zero]
  congr 1

theorem part3a {g : Nat} (A B H : Mat g Int) (hA : IsGLInt A) :
    IsEvenMat (sympAct A B H) ↔ IsEvenMat H := by
  obtain ⟨Ai, h1, _⟩ := hA
  have e1 : F g (Matrix.of Ai) * F g (Matrix.of A) = 1 := by
    have := congrArg (fun M => F g (Matrix.of M)) h1
    simp only [of_matMul, of_matId, map_mul, map_one] at this
    exact this
  rw [even_iff, even_iff, F_sympAct]
  set a := F g (Matrix.of A)
  set ai := F g (Matrix.of Ai)
  set h := F g (Matrix.of H)
  constructor
  · intro hz
    calc h = ai * a * h * (ai * a)ᵀ := by rw [e1]; simp
      _ = ai * (a * h * aᵀ) * aiᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz]; simp
  · intro hz; rw [hz]; simp

theorem part3b {g : Nat} (H : Mat g Int) :
    (∃ B : Mat g Int, IsSymmetric B ∧ sympAct (matId g) B H = matZero g) ↔
      (IsSymmetric H ∧ IsEvenMat H) := by
  have key : ∀ B : Mat g Int, sympAct (matId g) B H = fun i j => H i j + 2 * B i j := by
    intro B
    funext i j
    simp [sympAct, matAdd, matScale, matMul, finSumInt_eq, matId, matTranspose]
  constructor
  · rintro ⟨B, hB, hz⟩
    rw [key] at hz
    have e : ∀ i j, H i j + 2 * B i j = 0 := fun i j => congrFun (congrFun hz i) j
    refine ⟨fun i j => ?_, fun i j => ⟨-B i j, ?_⟩⟩
    · have := e i j; have := e j i; have := hB i j; omega
    · have := e i j; omega
  · rintro ⟨hs, he⟩
    choose m hm using he
    refine ⟨fun i j => -m i j, fun i j => ?_, ?_⟩
    · have := hm i j; have := hm j i; have := hs i j; show -m i j = -m j i; omega
    · rw [key]; funext i j; have := hm i j; simp only [matZero]; omega

end OMA.P_mo_101538

open OMA.P_mo_101538 in
/-- Block-matrix computations via `fromBlocks` for (1), direct field algebra for (2), reduction mod 2 for the parity invariant (3), and the off-diagonal odd entry for (4). -/
theorem OMA.solution : type_of% @OMA.S_mo_101538.main := by
  refine ⟨part1, fun g k _ h2 => part2 g k h2,
    ⟨fun g A B H hA => part3a A B H hA, fun g H => part3b H⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · intro i j; rfl
  · intro A B hA hz
    have := (part3a A B _ hA).1 (by rw [hz]; intro i j; exact ⟨0, rfl⟩)
    obtain ⟨m, hm⟩ := this 0 0
    have h00 : OMA.S_mo_101538.rhombicH1 0 0 = 1 := rfl
    rw [h00] at hm; omega
  · unfold OMA.S_mo_101538.IsSymmetric OMA.S_mo_101538.nonDividingH2; decide
  · intro A B hA hz
    have := (part3a A B _ hA).1 (by rw [hz]; intro i j; exact ⟨0, rfl⟩)
    obtain ⟨m, hm⟩ := this 0 1
    have h01 : OMA.S_mo_101538.nonDividingH2 0 1 = 1 := by decide
    rw [h01] at hm; omega
