import OMAStatements.S_mo_225030

namespace OMA.S_mo_225030.Aux
open OMA.S_mo_225030 Polynomial

lemma unit_const (p : Planeˣ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ s t : ℂ, ((p : Plane).eval (C s)).eval t = c := by
  obtain ⟨r, hr, hrp⟩ := Polynomial.isUnit_iff.1 p.isUnit
  obtain ⟨c, hc, hcr⟩ := Polynomial.isUnit_iff.1 hr
  refine ⟨c, hc.ne_zero, fun s t => ?_⟩
  rw [← hrp, ← hcr]
  simp

lemma not_compat (L M : Transition) (hL1 : L 1 1 = M 1 1)
    (hL2 : L 1 (Units.mk0 2 two_ne_zero) = 2 * M 1 (Units.mk0 2 two_ne_zero))
    (hM : M 1 (Units.mk0 2 two_ne_zero) ≠ 0) (hM1 : M 1 1 ≠ 0) : ¬ compatible L M := by
  rintro ⟨u, hu⟩
  obtain ⟨c1, hc1, e1⟩ := unit_const (u false false)
  obtain ⟨c2, hc2, e2⟩ := unit_const (u false true)
  have h1 := hu false false false true 0 1 0 1 1 1
    (fun k => by cases k <;> simp [row]) (fun k => by cases k <;> simp [row])
  have h2 := hu false false false true 0 (1/2) 0 2 1 (Units.mk0 2 two_ne_zero)
    (fun k => by cases k <;> simp [row]) (fun k => by cases k <;> norm_num [row])
  rw [e1, e2] at h1 h2
  rw [hL1] at h1
  rw [hL2] at h2
  have h1' : c2 = c1 := mul_right_cancel₀ hM1 (by rw [h1]; ring)
  rw [h1'] at h2
  have : c1 * M 1 (Units.mk0 2 two_ne_zero) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 this with h | h
  · exact hc1 h
  · exact hM h

lemma inv_iff {R : Type} [CommRing R] (a : Rˣ) (s : R) : s = ↑a⁻¹ ↔ 1 = ↑a * s := by
  constructor
  · rintro rfl; simp
  · intro h
    calc s = ↑a⁻¹ * (↑a * s) := by simp
      _ = ↑a⁻¹ := by rw [← h, mul_one]

end OMA.S_mo_225030.Aux

open OMA.S_mo_225030 OMA.S_mo_225030.Aux Polynomial in
/-- Direct case analysis on the two charts; units of ℂ[X][X] are nonzero constants, which rules
out the two compatibilities. -/
theorem OMA.solution : type_of% @OMA.S_mo_225030.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ j t
    refine ⟨fun r => ⟨fun k => if k = j then Polynomial.C r else 0, ?_⟩, fun i s => ?_⟩
    · cases j <;> simp [directImage, q, row]
    · have key : detRow (row i s) (row j t) = 0 → ∃ c : Rˣ, change (row j t) (row i s) c := by
        intro h
        cases i <;> cases j <;> simp [detRow, row] at h
        · exact ⟨1, fun k => by
            cases k <;> simp [row] <;> first | linear_combination h | linear_combination -h⟩
        · exact ⟨Units.mkOfMulEqOne s t (by linear_combination -h),
            fun k => by cases k <;> simp [row] <;> linear_combination h⟩
        · exact ⟨Units.mkOfMulEqOne s t (by linear_combination h),
            fun k => by cases k <;> simp [row] <;> linear_combination -h⟩
        · exact ⟨1, fun k => by
            cases k <;> simp [row] <;> first | linear_combination h | linear_combination -h⟩
      have back : ∀ c : R, (∀ k, row i s k = c * row j t k) → detRow (row i s) (row j t) = 0 := by
        intro c hc
        simp only [detRow, hc]
        ring
      refine ⟨⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩, ⟨key, fun ⟨c, hc⟩ => back c hc⟩⟩
      · obtain ⟨c, hc⟩ := key h
        have hc' : ∀ k, row i s k = c * row j t k := hc
        exact ⟨c, fun v => by simp only [q, hc']; ring⟩
      · have h0 := hc (fun k => if k then 0 else 1)
        have h1 := hc (fun k => if k then 1 else 0)
        simp [q] at h0 h1
        exact back c (fun k => by cases k <;> simp [h0, h1])
  · intro R _ x x' y y' a b hx hy
    have hx' : ∀ k, x' k = a * x k := hx
    have hy' : ∀ k, y' k = b * y k := hy
    refine ⟨fun v => ?_, hx true, hy true, ?_⟩
    · simp only [directImage, q, hy']; ring
    · simp only [detRow, hx', hy']; ring
  · intro i j
    refine ⟨by cases i <;> simp [row, Polynomial.X_ne_zero],
      by cases j <;> simp [row, Polynomial.X_ne_zero], ?_⟩
    cases i <;> cases j <;> simp only [detRow, row] <;> simp <;> intro h <;>
      have := congrArg (Polynomial.coeff · 0) h <;> simp at this
  · intro R _ i k s t a
    cases i <;> cases k <;> simp [change, row, Bool.forall_bool]
    · intro h1
      have ha := Units.val_eq_one.1 h1.symm
      subst ha
      simp [eq_comm]
    · intro _; rw [inv_iff a s]
    · rw [inv_iff a s, and_comm]
    · constructor
      · rintro ⟨h1, h2⟩
        have ha := Units.val_eq_one.1 h2.symm
        subst ha
        simp at h1 ⊢
        exact h1.symm
      · rintro ⟨h1, -, h3⟩
        have ha := Units.val_eq_one.1 h1.symm
        subst ha
        simp [h3]
  · intro R _ x; simp [detRow, row]
  · intro R _ y v w p
    constructor
    · simp only [directImage, q, Pi.add_apply, Polynomial.eval_add]; ring
    · simp only [directImage, q, Polynomial.eval_mul]; ring
  · intro L
    refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
    · funext a b
      have := h (fun k => if k then 0 else 1) (fun k => if k then 1 else 0) a b
      simp [detRow] at this
      simp [tensor, first, second, this]
    · rintro rfl x y a b; simp only [detRow, tensor, first, second]; ring
    · funext a b
      have := h (fun _ => 1) (fun _ => 1) a b
      simp at this
      simp [first, this]
    · rintro rfl x y a b; simp [first]
    · funext a b
      have := h (fun _ => 1) (fun _ => 1) a b
      simp at this
      simp [second, this]
    · rintro rfl x y a b; simp [second]
  · exact not_compat _ _ (by simp [tensor, first, second])
      (by simp [tensor, first, second]) (by simp [first]) (by simp [first])
  · exact not_compat _ _ (by simp [second]) (by simp [second]) (by simp) (by simp)
