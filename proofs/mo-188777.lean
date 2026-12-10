import OMAStatements.S_mo_188777
import Mathlib.Tactic

open OMA.S_mo_188777 in
/-- Rees-algebra claims by induction on `InIdealPow`; the blowup claims are integer polynomial
identities (the incidence form scales by the determinant); witnesses by direct computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_188777.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro G A Gr R act I hact hI hinv
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hact
    obtain ⟨i0, iadd, imul⟩ := hI
    refine ⟨?_, ?_, ?_⟩
    · have key : ∀ n a, InIdealPow R I n a → 1 ≤ n → I a := by
        intro n a h
        induction h with
        | zero_deg a => intro h; omega
        | zero_elem d => intro _; exact i0
        | add_elem _ _ ihx ihy => intro hn; exact iadd _ _ (ihx hn) (ihy hn)
        | mul_step ha _ _ => intro _; exact imul _ _ ha
      intro d a h
      exact key (d + 1) a h (by omega)
    · intro d g a h
      induction h with
      | zero_deg a => exact InIdealPow.zero_deg _
      | zero_elem d => rw [h3]; exact InIdealPow.zero_elem d
      | add_elem _ _ ihx ihy => rw [h5]; exact InIdealPow.add_elem ihx ihy
      | mul_step ha _ ihb => rw [h6]; exact InIdealPow.mul_step (hinv g _ ha) ihb
    · intro act' e0 ez eadd emul d g a h
      induction h with
      | zero_deg a => exact e0 g a
      | zero_elem d => rw [ez, h3]
      | add_elem _ _ ihx ihy => rw [eadd, h5, ihx, ihy]
      | mul_step ha hb ihb => rw [emul _ _ _ _ ha hb, ihb, h6]
  · intro G X X' Y actX actX' actY pi U f hpi hU hf
    refine ⟨fun g x' h => ?_, fun g x' h => ?_⟩
    · rw [hpi]; exact hU g _ h
    · rw [hpi]; exact hf g _ h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩ hM ⟨⟨x, y⟩, ⟨u, v⟩⟩ ⟨hne, hinc⟩
      simp only [IsGL2, matDet] at hM
      simp only [InBl0, actBl0, actVec, ne_eq, Prod.mk.injEq] at hne hinc ⊢
      refine ⟨?_, ?_⟩
      · rintro ⟨h1, h2⟩
        apply hne
        have hu : (a * d - b * c) * u = 0 := by linear_combination d * h1 - b * h2
        have hv : (a * d - b * c) * v = 0 := by linear_combination a * h2 - c * h1
        rcases hM with hM | hM <;> rw [hM] at hu hv <;> constructor <;> linarith
      · linear_combination (a * d - b * c) * hinc
    · rintro ⟨a, b, c, d⟩ ⟨p1, p2⟩ ⟨q1, q2⟩ h
      simp only [projEquiv, actVec] at h ⊢
      linear_combination (a * d - b * c) * h
    · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩; simp [actBl0, actVec, matId]
    · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ ⟨⟨x, y⟩, ⟨u, v⟩⟩
      simp only [actBl0, actVec, matMul, Prod.mk.injEq]
      refine ⟨⟨by ring, by ring⟩, by ring, by ring⟩
    · intro M pt; rfl
    · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ ⟨_, hinc⟩ _
      simp only [projEquiv, projBl0, piBl0] at hinc ⊢
      linarith
    · intro M pt; rfl
  · refine ⟨Or.inl (by simp [matDet, rotMat]), ⟨by simp, by simp⟩, rfl, ?_, ?_, ?_⟩
    · simp [actBl0, actVec, rotMat]
    · simp [projEquiv]
    · simp [actVec, rotMat]
