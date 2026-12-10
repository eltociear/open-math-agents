import OMAStatements.S_mo_131186
import Mathlib

open OMA.S_mo_131186

namespace OMA.S_mo_131186.Aux

variable {A : Type} {G : AbGroupData A}

lemma nadd (h : IsAbGroup G) (a : A) : G.add (G.neg a) a = G.zero := by
  rw [h.2.2.2.1]; exact h.2.2.2.2 a

lemma neg_unique (h : IsAbGroup G) {u w : A} (huw : G.add u w = G.zero) : G.neg u = w := by
  calc G.neg u = G.add (G.neg u) G.zero := (h.2.2.1 _).symm
    _ = G.add (G.neg u) (G.add u w) := by rw [huw]
    _ = G.add (G.add (G.neg u) u) w := (h.1 _ _ _).symm
    _ = w := by rw [nadd h, h.2.1]

lemma neg_zero' (h : IsAbGroup G) : G.neg G.zero = G.zero := neg_unique h (h.2.1 _)

lemma neg_neg' (h : IsAbGroup G) (a : A) : G.neg (G.neg a) = a := neg_unique h (nadd h a)

lemma add4 (h : IsAbGroup G) (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [h.1, ← h.1 b, h.2.2.2.1 b c, h.1 c, ← h.1]

lemma neg_add' (h : IsAbGroup G) (a b : A) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply neg_unique h
  rw [add4 h, h.2.2.2.2, h.2.2.2.2, h.2.1]

lemma sub_eq_zero' (h : IsAbGroup G) (a b : A) : G.add a (G.neg b) = G.zero ↔ a = b := by
  constructor
  · intro hab
    calc a = G.add a G.zero := (h.2.2.1 a).symm
      _ = G.add a (G.add (G.neg b) b) := by rw [nadd h]
      _ = G.add (G.add a (G.neg b)) b := (h.1 _ _ _).symm
      _ = b := by rw [hab, h.2.1]
  · rintro rfl; exact h.2.2.2.2 a

lemma lang_hom {fr : A → A} (h : IsAbGroup G) (hf : IsGroupHom G G fr) :
    IsGroupHom G G (langMap G fr) := by
  refine ⟨?_, ?_, ?_⟩
  · show G.add (fr G.zero) (G.neg G.zero) = G.zero
    rw [hf.1, neg_zero' h, h.2.1]
  · intro x y
    show G.add (fr (G.add x y)) (G.neg (G.add x y)) = G.add (G.add (fr x) (G.neg x)) (G.add (fr y) (G.neg y))
    rw [hf.2.1, neg_add' h, add4 h]
  · intro x
    show G.add (fr (G.neg x)) (G.neg (G.neg x)) = G.neg (G.add (fr x) (G.neg x))
    rw [hf.2.2, neg_add' h, neg_neg' h]

lemma lang_zero_iff {fr : A → A} (h : IsAbGroup G) (u : A) :
    langMap G fr u = G.zero ↔ fr u = u := sub_eq_zero' h _ _

end OMA.S_mo_131186.Aux

open OMA.S_mo_131186.Aux in
/-- Abstract group algebra from the given axioms for part 1; finite decision for parts 2–3. -/
theorem OMA.solution : type_of% @OMA.S_mo_131186.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H G GH GG d frH frG hH hG hd hfH hfG hcomm
    have hLH := lang_hom hH hfH
    have hLG := lang_hom hG hfG
    refine ⟨⟨hLH, hLG, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro u; unfold langMap; rw [hd.2.1, hd.2.2, hcomm]
    · intro obj
      exact ⟨by rw [hd.1, hG.2.1], by rw [hLH.1, hH.2.1]⟩
    · rintro a b c u v ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨?_, ?_⟩
      · rw [hd.2.1, hG.1, h1, h3]
      · rw [hLH.2.1, hH.1, h2, h4]
    · rintro a b u ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [hd.2.2, ← h1, ← hG.1, nadd hG, hG.2.1]
      · rw [hLH.2.2, ← h2, ← hH.1, nadd hH, hH.2.1]
    · intro u
      simp only [HofibMor, hG.2.2.1, hH.2.2.1]
      rw [lang_zero_iff hH]
    · intro hd0 hsurj
      refine ⟨?_, ?_, ?_⟩
      · intro obj
        simp only [HofibObj, hd0, hG.2.1]
        exact lang_zero_iff hG _
      · intro a b
        constructor
        · rintro ⟨u, h1, _⟩
          rw [← h1, hd0, hG.2.1]
        · intro hab
          obtain ⟨u, hu⟩ := hsurj (GH.add b.2 (GH.neg a.2))
          refine ⟨u, ?_, ?_⟩
          · rw [hd0, hG.2.1, hab]
          · rw [hu, hH.1, nadd hH, hH.2.2.1]
      · intro obj u
        simp only [HofibMor, hd0, hG.2.1, true_and]
        rw [← lang_zero_iff (fr := frH) hH u]
        constructor
        · intro h2
          calc langMap GH frH u = GH.add (langMap GH frH u) GH.zero := (hH.2.2.1 _).symm
            _ = GH.add (langMap GH frH u) (GH.add obj.2 (GH.neg obj.2)) := by rw [hH.2.2.2.2]
            _ = GH.add (GH.add (langMap GH frH u) obj.2) (GH.neg obj.2) := (hH.1 _ _ _).symm
            _ = GH.zero := by rw [h2, hH.2.2.2.2]
        · intro h0; rw [h0, hH.2.1]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold f9Fr f9Mul; decide
    · unfold f9Lang f9Fr f9Mul f9Inv; decide
    · unfold f9Lang f9Fr f9Mul f9Inv; decide
    · unfold f9Lang f9Fr f9Mul f9Inv; decide
    · unfold f9Lang f9Fr f9Mul f9Inv; decide
    · decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold dualCube dualMul; decide
    · unfold dualInv1 dualMul; decide
    · unfold dualCube dualInv1 dualMul; decide
    · decide
