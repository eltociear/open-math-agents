import OMAStatements.S_mo_102915
import Mathlib

open OMA.S_mo_102915

namespace OMA.S_mo_102915.Aux

variable {A : Type} {G : AbGroupData A}

lemma neg_add (h : IsAbGroup G) (a : A) : G.add (G.neg a) a = G.zero := by
  rw [h.2.2.2.1]; exact h.2.2.2.2 a

lemma eq_of_sub (h : IsAbGroup G) {a b : A} (hab : G.add a (G.neg b) = G.zero) : a = b := by
  calc a = G.add a G.zero := (h.2.2.1 a).symm
    _ = G.add a (G.add (G.neg b) b) := by rw [neg_add h]
    _ = G.add (G.add a (G.neg b)) b := (h.1 _ _ _).symm
    _ = b := by rw [hab, h.2.1]

lemma neg_unique (h : IsAbGroup G) {u w : A} (huw : G.add u w = G.zero) : G.neg u = w := by
  calc G.neg u = G.add (G.neg u) G.zero := (h.2.2.1 _).symm
    _ = G.add (G.neg u) (G.add u w) := by rw [huw]
    _ = G.add (G.add (G.neg u) u) w := (h.1 _ _ _).symm
    _ = w := by rw [neg_add h, h.2.1]

lemma neg_sub (h : IsAbGroup G) (a b : A) :
    G.neg (G.add a (G.neg b)) = G.add b (G.neg a) := by
  apply neg_unique h
  calc G.add (G.add a (G.neg b)) (G.add b (G.neg a))
      = G.add a (G.add (G.neg b) (G.add b (G.neg a))) := h.1 _ _ _
    _ = G.add a (G.add (G.add (G.neg b) b) (G.neg a)) := by rw [h.1]
    _ = G.zero := by rw [neg_add h, h.2.1, h.2.2.2.2]

lemma sub_trans (h : IsAbGroup G) (a b c : A) :
    G.add (G.add a (G.neg b)) (G.add b (G.neg c)) = G.add a (G.neg c) := by
  calc G.add (G.add a (G.neg b)) (G.add b (G.neg c))
      = G.add a (G.add (G.neg b) (G.add b (G.neg c))) := h.1 _ _ _
    _ = G.add a (G.add (G.add (G.neg b) b) (G.neg c)) := by rw [h.1]
    _ = G.add a (G.neg c) := by rw [neg_add h, h.2.1]

end OMA.S_mo_102915.Aux

open OMA.S_mo_102915.Aux in
/-- Abstract group algebra from the given axioms for part 1; finite decision for parts 2–3. -/
theorem OMA.solution : type_of% @OMA.S_mo_102915.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro J1 J2 G1 G2 phiPull phiPush d hφ hcomp x hx
    rw [← hcomp x, hx, hφ.1]
  · intro P1 P2 M G1 G2 GM phiPush h2 hM hφ
    have hconst : ∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
        ∀ y1 y2 : P2, CosetRel G2 phiPush y1 y2 → chi y1 = chi y2 := by
      rintro chi ⟨hχ, hk⟩ y1 y2 ⟨x, hx⟩
      apply eq_of_sub hM
      rw [← hχ.2.2, ← hχ.2.1, hx, hk]
    refine ⟨⟨?_, ?_, ?_⟩, hconst, ?_, ?_, ?_⟩
    · intro y
      exact ⟨G1.zero, by rw [h2.2.2.2.2, hφ.1]⟩
    · rintro y1 y2 ⟨x, hx⟩
      exact ⟨G1.neg x, by rw [hφ.2.2, ← hx, neg_sub h2]⟩
    · rintro y1 y2 y3 ⟨x, hx⟩ ⟨x', hx'⟩
      exact ⟨G1.add x x', by rw [hφ.2.1, ← hx, ← hx', sub_trans h2]⟩
    · rintro y1 y2 chi ⟨hχ, _⟩
      exact hχ.2.1 y1 y2
    · rintro x chi ⟨_, hk⟩
      exact hk x
    · intro hsep y1 y2
      exact ⟨hsep y1 y2, fun hc chi hchi => hconst chi hchi y1 y2 hc⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold char3Eval isog3Push; decide
    · unfold evIsog3; decide
    · unfold evIsog3; decide
    · unfold evIsog3; decide
    · unfold evIsog3; decide
    · unfold char3Eval; decide
  · unfold f9Cube f9Mul; decide
