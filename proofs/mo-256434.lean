import OMAStatements.S_mo_256434
/-- By the Schur complement with identity corner, the bordered determinant for x :: xs at border b equals the one for xs at border T b; by induction the value is linear in b with coefficients skewP, so the unit border at u gives skewP at u. -/
theorem OMA.solution : type_of% @OMA.S_mo_256434.main := by
  open OMA.S_mo_256434 in
  intro F _ q t outer inner
  classical
  have key : ∀ (xs : List F) (b : Matrix (Shape outer) Unit F),
      (blocks outer q t xs).value b = ∑ v, b v () * skewP q t xs v := by
    intro xs
    induction xs with
    | nil =>
      intro b
      change Matrix.det ((0 : Matrix Unit Unit F) + (Matrix.of fun _ u =>
        if u = (⟨outer, le_rfl⟩ : Shape outer) then (1 : F) else 0 :
          Matrix Unit (Shape outer) F) * b * (1 : Matrix Unit Unit F)) = _
      rw [Matrix.det_unique]
      simp [Matrix.mul_apply, skewP]
    | cons x xs ih =>
      intro b
      let B := blocks outer q t xs
      let T : Matrix (Shape outer) (Shape outer) F := Matrix.of fun v u => strip q t x u v
      have h1 : (blocks outer q t (x :: xs)).value b = B.value (T * b) := by
        let _ := B.ft
        let _ := B.de
        show (Matrix.fromBlocks 1 0 (-(B.L * T)) B.A +
            (Matrix.of fun i j => Sum.elim (fun a => (1 : Matrix (Shape outer) (Shape outer) F) a j)
              (fun _ => 0) i : Matrix (Shape outer ⊕ B.idx) (Shape outer) F) * b *
            (Matrix.of fun _ j => Sum.elim (fun _ => 0) (B.R ()) j :
              Matrix Unit (Shape outer ⊕ B.idx) F)).det =
          (B.A + B.L * (T * b) * B.R).det
        have hM : Matrix.fromBlocks 1 0 (-(B.L * T)) B.A +
            (Matrix.of fun i j => Sum.elim (fun a => (1 : Matrix (Shape outer) (Shape outer) F) a j)
              (fun _ => 0) i : Matrix (Shape outer ⊕ B.idx) (Shape outer) F) * b *
            (Matrix.of fun _ j => Sum.elim (fun _ => 0) (B.R ()) j :
              Matrix Unit (Shape outer ⊕ B.idx) F) =
            Matrix.fromBlocks 1 (b * B.R) (-(B.L * T)) B.A := by
          have hL : (Matrix.of fun i j => Sum.elim
              (fun a => (1 : Matrix (Shape outer) (Shape outer) F) a j) (fun _ => 0) i :
              Matrix (Shape outer ⊕ B.idx) (Shape outer) F) = Matrix.fromRows 1 0 := by
            ext i j
            rcases i with a | a <;> rfl
          have hR : (Matrix.of fun _ j => Sum.elim (fun _ => 0) (B.R ()) j :
              Matrix Unit (Shape outer ⊕ B.idx) F) = Matrix.fromCols 0 B.R := by
            ext i j
            rcases j with a | a <;> rfl
          rw [hL, hR, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
          simp
        rw [hM, Matrix.det_fromBlocks_one₁₁]
        congr 1
        rw [Matrix.neg_mul, sub_neg_eq_add]
        simp only [Matrix.mul_assoc]
      rw [h1, ih]
      simp only [skewP, Matrix.mul_apply, T, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have main' : ∀ xs, skewP q t xs inner = formula q t xs inner := by
    intro xs
    rw [formula, key]
    simp
  exact ⟨main', fun n => main' _⟩
