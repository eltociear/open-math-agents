import OMAStatements.S_mo_326944
namespace OMA.P_mo_326944
open OMA.S_mo_326944

def one : Circle := ⟨1, 0, by norm_num⟩
def neg : Circle := ⟨-1, 0, by norm_num⟩

@[simp] lemma one_ne_neg : one ≠ neg := by
  intro h
  have := congrArg Circle.c h
  simp [one, neg] at this
  norm_num at this

@[simp] lemma neg_ne_one : neg ≠ one := fun h => one_ne_neg h.symm

lemma circ (a : Circle) (hs : a.s = 0) : a = one ∨ a = neg := by
  obtain ⟨c, s, h⟩ := a
  simp only at hs
  subst hs
  have : (c - 1) * (c + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h1 | h1
  · left
    have : c = 1 := by linarith
    subst this; rfl
  · right
    have : c = -1 := by linarith
    subst this; rfl

lemma key (p : Point) (h : critical p) :
    p = (neg, neg, neg) ∨ p = (one, neg, neg) ∨ p = (neg, one, neg) ∨
    p = (one, neg, one) ∨ p = (neg, one, one) ∨ p = (neg, neg, one) := by
  obtain ⟨x, y, t⟩ := p
  rcases h with ⟨_, h1, h2⟩ | ⟨hn, h1, h2, h3⟩
  · have := t.unit
    simp only at h1 h2
    rw [h1, h2] at this; norm_num at this
  · simp only at h1 h2 h3
    have ht := t.unit
    rw [h3] at ht
    have hc : t.c ≠ 0 := by intro h0; rw [h0] at ht; norm_num at ht
    have hx : x.s = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hc
    have hy : y.s = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hc
    rcases circ x hx with rfl | rfl <;> rcases circ y hy with rfl | rfl <;>
      rcases circ t h3 with rfl | rfl <;> simp_all [central, one, neg]

lemma crit_mem (p : Point) (h : critical p) : ¬central p ∧
      (p.1.c * p.2.2.c) * (p.2.1.c * p.2.2.c) * (-p.2.2.c) ≠ 0 := by
  rcases key p h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [central, one, neg]

lemma a0 : atIndex 0 = {(neg, neg, neg)} := by
  ext p
  simp only [atIndex, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hi⟩
    rcases key p hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [index, negCount, one, neg] at hi <;> simp
  · rintro rfl
    norm_num [critical, central, index, negCount, one, neg]

lemma a1 : atIndex 1 = {(one, neg, neg), (neg, one, neg)} := by
  ext p
  simp only [atIndex, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hc, hi⟩
    rcases key p hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [index, negCount, one, neg] at hi <;> simp
  · rintro (rfl | rfl) <;> norm_num [critical, central, index, negCount, one, neg]

lemma a2 : atIndex 2 = {(one, neg, one), (neg, one, one)} := by
  ext p
  simp only [atIndex, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hc, hi⟩
    rcases key p hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [index, negCount, one, neg] at hi <;> simp
  · rintro (rfl | rfl) <;> norm_num [critical, central, index, negCount, one, neg]

lemma a3 : atIndex 3 = {(neg, neg, one)} := by
  ext p
  simp only [atIndex, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hi⟩
    rcases key p hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [index, negCount, one, neg] at hi <;> simp
  · rintro rfl
    norm_num [critical, central, index, negCount, one, neg]

lemma c0 : (atIndex 0).ncard = 1 := by rw [a0, Set.ncard_singleton]
lemma c1 : (atIndex 1).ncard = 2 := by
  rw [a1, Set.ncard_pair]; simp
lemma c2 : (atIndex 2).ncard = 2 := by
  rw [a2, Set.ncard_pair]; simp
lemma c3 : (atIndex 3).ncard = 1 := by rw [a3, Set.ncard_singleton]

lemma obs : obstruction := by
  intro A B _ f g m₂ m₃ U W hg0 hsurj hinj h2 h3
  obtain ⟨a, ha⟩ := hsurj (1, 0, 0) (by simp [d])
  obtain ⟨b, hb⟩ := hsurj (0, 1, 0) (by simp [d])
  refine ⟨a, b, fun h0 => ?_⟩
  have haa : m₂ a a = 0 := by
    apply hinj _ (-(U a a))
    have e := h2 a a
    rw [ha] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun z => z.2.1) e
    have e3 := congrArg (fun z => z.2.2) e
    simp [d, wedge] at e1 e2 e3
    ext <;> simp [d] <;> linarith
  have hab : m₂ a b = 0 := by
    apply hinj _ ((0, 0, 1) - U a b)
    have e := h2 a b
    rw [ha, hb] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun z => z.2.1) e
    have e3 := congrArg (fun z => z.2.2) e
    simp [d, wedge] at e1 e2 e3
    ext <;> simp [d] <;> linarith
  have e := h2 a b
  rw [hab, hg0, ha, hb] at e
  have e1 := congrArg Prod.fst e
  simp [d, wedge] at e1
  have f3 := h3 a a b haa hab
  rw [h0, hg0, ha, hb] at f3
  have f2 := congrArg (fun z => z.2.1) f3
  simp [d, wedge] at f2
  linarith

end OMA.P_mo_326944

open OMA.P_mo_326944 in
/-- Critical points are the six sign patterns (±1,±1,±1) off (1,1,·), counted by index; the obstruction follows from the Massey-type identity on f a = x, f b = y. -/
theorem OMA.solution : type_of% @OMA.S_mo_326944.main := by
  refine ⟨crit_mem, c0, c1, c2, c3, ?_, obs⟩
  intro r s t h0 h1 h2
  rw [c0] at h0; rw [c1] at h1; rw [c2] at h2
  omega
