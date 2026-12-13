import OMAStatements.S_mo_389731
import Mathlib

open OMA.S_mo_389731 in
/-- Unfold the operad and infinitesimal bimodule axioms; each clause is an axiom instance, and the coboundary/cocycle clauses reduce to abelian group identities after applying associativity and additivity. -/
theorem OMA.solution : type_of% @OMA.S_mo_389731.main := by
  intro O M _ _ HO idOp circ HM lcirc rcirc hO hM
  obtain ⟨hOgr, hid, cl1, cl2, hcl, hassoc, hlu, hru⟩ := hO
  obtain ⟨hMgr, ll1, ll2, rl1, rl2, hlcl, hrcl, hla, hmix, hra, hllu, hrru⟩ := hM
  have rneg : ∀ n x g, rcirc n (-x) g = -rcirc n x g := fun n x g =>
    (AddMonoidHom.mk' (fun x => rcirc n x g) (fun a b => rl1 n a b g)).map_neg x
  have lneg : ∀ n f x, lcirc n f (-x) = -lcirc n f x := fun n f x =>
    (AddMonoidHom.mk' (fun x => lcirc n f x) (fun a b => ll2 n f a b)).map_neg x
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k l i j f g hf hg hi hj
    exact ⟨hcl k l i f g hf hg hi, by omega⟩
  · intro k l i j r f g h hf hg hi hj
    rw [hassoc k l i j f g h hf hg hi hj, add_assoc]
  · intro i f
    rw [hlu, zero_add]
  · intro k i f hf hi
    rw [hru k i f hf hi, add_zero]
  · intro k l i j r f g x hf hg hi hj
    rw [hla k l i j f g x hf hg hi hj, add_assoc]
  · intro k l i j r f x g hf hx hi hj
    rw [hmix k l i j f x g hf hx hi hj, add_assoc]
  · intro k l i j r x g h hx hg hi hj
    rw [hra k l i j x g h hx hg hi hj, add_assoc]
  · intro i x
    rw [hllu, zero_add]
  · intro k i x hx hi
    rw [hrru k i x hx hi, add_zero]
  · rintro D ⟨hD1, hD2⟩
    have h := hD2 0 0 0 idOp idOp hid hid le_rfl
    rw [hlu, hllu, hrru 0 0 _ (hD1 0 idOp hid) le_rfl] at h
    have h' : D idOp + D idOp = D idOp + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  · rintro μ ⟨_, hμ⟩ k l m i j f g h hf hg hh hi hj
    have e := hμ k l m i j f g h hf hg hh hi hj
    rw [show lcirc i f (μ j g h) + -(μ (i + j) (circ i f g) h) + μ i f (circ j g h) +
        -(rcirc (i + j) (μ i f g) h) =
        (μ i f (circ j g h) + lcirc i f (μ j g h)) -
        (μ (i + j) (circ i f g) h + rcirc (i + j) (μ i f g) h) by abel, ← e, sub_self]
  · intro η hη
    refine ⟨?_, ?_⟩
    · intro k l i f g hf hg hi
      obtain ⟨_, hadd, hneg⟩ := hMgr (k + l)
      unfold operadCoboundary
      exact hadd _ _ (hadd _ _ (hlcl k l i f (η g) hf (hη l g hg) hi)
        (hneg _ (hη (k + l) _ (hcl k l i f g hf hg hi))))
        (hrcl k l i (η f) g (hη k f hf) hg hi)
    · intro k l m i j f g h hf hg hh hi hj
      simp only [operadCoboundary, rl1, ll2, rneg, lneg]
      rw [hla k l i j f g (η h) hf hg hi hj, hassoc k l i j f g h hf hg hi hj,
        hmix k l i j f (η g) h hf (hη l g hg) hi hj, hra k l i j (η f) g h (hη k f hf) hg hi hj]
      abel
  · intro η hη
    constructor
    · intro h
      refine ⟨hη, fun k l i f g hf hg hi => ?_⟩
      have e := h k l i f g hf hg hi
      unfold operadCoboundary at e
      have e2 : -(η (circ i f g) - (rcirc i (η f) g + lcirc i f (η g))) = 0 := by
        rw [← e]; abel
      exact sub_eq_zero.mp (neg_eq_zero.mp e2)
    · rintro ⟨_, hd⟩ k l i f g hf hg hi
      unfold operadCoboundary
      rw [hd k l i f g hf hg hi]; abel
