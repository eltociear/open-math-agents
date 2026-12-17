import OMAStatements.S_mo_234054

namespace OMA.P_mo_234054

open OMA.S_mo_234054

lemma linear_of_hom1 (p : MvPolynomial (Fin 2) ℂ) (hp : p.IsHomogeneous 1) :
    ∃ a b : ℂ, ∀ x y : ℂ, MvPolynomial.eval ![x, y] p = a * x + b * y := by
  have hmem : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 1 := hp
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X,
    Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c 0, c 1, fun x y => ?_⟩
  rw [← hc]
  simp [Fin.sum_univ_two]

lemma inj_of_deg1 (f : Line → Line) (hf : HasDegree f 1) :
    ∃ S : Set Line, S.Finite ∧ Set.InjOn f Sᶜ := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  obtain ⟨a0, a1, ha⟩ := linear_of_hom1 p hp
  obtain ⟨b0, b1, hb⟩ := linear_of_hom1 q hq
  have h' : ∀ x y : ℂ, x ≠ 0 ∨ y ≠ 0 →
      (a0 * x + a1 * y ≠ 0 ∨ b0 * x + b1 * y ≠ 0) ∧
        f (proj x y) = proj (a0 * x + a1 * y) (b0 * x + b1 * y) := by
    intro x y hxy
    have := h x y hxy
    simp only [ha, hb] at this
    exact this
  have hdet : a0 * b1 - a1 * b0 ≠ 0 := by
    intro hd
    by_cases hA : a0 = 0 ∧ a1 = 0
    · rcases hA with ⟨h0, h1⟩
      by_cases hB : b0 = 0 ∧ b1 = 0
      · have := (h' 1 0 (Or.inl one_ne_zero)).1
        simp [h0, h1, hB.1, hB.2] at this
      · have hxy : b1 ≠ 0 ∨ -b0 ≠ 0 := by
          by_contra hc
          simp only [not_or, not_not, neg_eq_zero] at hc
          exact hB ⟨hc.2, hc.1⟩
        have := (h' b1 (-b0) hxy).1
        apply this.elim
        · intro hh; apply hh; rw [h0, h1]; ring
        · intro hh; apply hh; ring
    · have hxy : a1 ≠ 0 ∨ -a0 ≠ 0 := by
        by_contra hc
        simp only [not_or, not_not, neg_eq_zero] at hc
        exact hA ⟨hc.2, hc.1⟩
      have := (h' a1 (-a0) hxy).1
      apply this.elim
      · intro hh; apply hh; ring
      · intro hh; apply hh; linear_combination -hd
  refine ⟨{none, some (-b1 / b0)}, by simp, ?_⟩
  have key : ∀ s : ℂ, some s ∉ ({none, some (-b1 / b0)} : Set Line) →
      b0 * s + b1 ≠ 0 ∧ f (some s) = some ((a0 * s + a1) / (b0 * s + b1)) := by
    intro s hs
    have hne : b0 * s + b1 ≠ 0 := by
      intro h0
      apply hs
      by_cases hb0 : b0 = 0
      · exfalso
        simp [hb0] at h0
        apply hdet
        simp [hb0, h0]
      · right
        simp only [Set.mem_singleton_iff, Option.some.injEq]
        field_simp
        linear_combination h0
    refine ⟨hne, ?_⟩
    have := (h' s 1 (Or.inr one_ne_zero)).2
    simp only [mul_one] at this
    rw [show (some s : Line) = proj s 1 by simp [proj]] at *
    rw [this]
    simp [proj, hne]
  rintro (_ | s) hs (_ | t) ht hst
  · rfl
  · exact absurd (Set.mem_insert _ _) hs
  · exact absurd (Set.mem_insert _ _) ht
  · obtain ⟨hs1, hs2⟩ := key s hs
    obtain ⟨ht1, ht2⟩ := key t ht
    rw [hs2, ht2, Option.some.injEq, div_eq_div_iff hs1 ht1] at hst
    have : (a0 * b1 - a1 * b0) * (s - t) = 0 := by linear_combination hst
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hdet
    · rw [sub_eq_zero.mp h0]

lemma n_eq_one (A : StableMap 2 2) : A.n = 1 ∧ ∀ i, A.deg i = 1 := by
  classical
  obtain ⟨n, G, tree, node, distinct, f, deg, morph, glue, stable, total⟩ := A
  have hsum : ∑ i, deg i = 1 := by omega
  have hpt : ∀ v, 3 ≤ G.degree v + 3 * deg v := by
    intro v
    by_cases h0 : deg v = 0
    · have := stable v h0
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        SimpleGraph.card_neighborSet_eq_degree] at this
      omega
    · omega
  have hs : ∑ v, 3 ≤ ∑ v, (G.degree v + 3 * deg v) := Finset.sum_le_sum fun v _ => hpt v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  have he := tree.card_edgeFinset
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs he
  have hne : 0 < n := Fin.pos_iff_nonempty.mpr tree.connected.nonempty
  have hn : n = 1 := by omega
  subst hn
  refine ⟨rfl, fun i => ?_⟩
  simpa [Fin.sum_univ_one, Subsingleton.elim i 0] using hsum

def base : StableMap 2 2 where
  n := 1
  G := ⊥
  tree := ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩
  node := fun _ _ => none
  distinct := fun i => by simp
  f := fun _ => id
  deg := fun _ => 1
  morphism := fun _ => ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.isHomogeneous_X _ _,
    MvPolynomial.isHomogeneous_X _ _, fun x y hxy => by simpa using hxy⟩
  glue := fun i j h => absurd h (by simp)
  stable := fun i h => absurd h (by simp)
  total := by simp

lemma iso_base (A : StableMap 2 2) : Isomorphic A base := by
  obtain ⟨hn, hdeg⟩ := n_eq_one A
  obtain ⟨n, G, tree, node, distinct, f, deg, morph, glue, stable, total⟩ := A
  simp only at hn hdeg
  subst hn
  refine ⟨⟨Equiv.refl _, fun {a b} => ?_⟩, f, fun i => ?_, fun i j hij => ?_, fun i x => rfl⟩
  · rw [Subsingleton.elim a b]
    simp [base]
  · have := morph i
    rwa [hdeg i] at this
  · exact absurd hij (by rw [Subsingleton.elim i j]; exact G.irrefl)

end OMA.P_mo_234054

open OMA.P_mo_234054

/-- With d = e = 2 every stable map has a single degree-one component, so the moduli space is one point and degree-one maps are injective off a finite set. -/
theorem OMA.solution : type_of% @OMA.S_mo_234054.main := by
  have hsub : Subsingleton (OMA.S_mo_234054.Moduli 2 2) := by
    constructor
    intro a b
    induction a using Quot.ind with | mk A => ?_
    induction b using Quot.ind with | mk B => ?_
    rw [Quot.sound (iso_base A), Quot.sound (iso_base B)]
  refine ⟨2, 2, by norm_num, by norm_num, ⟨Quot.mk _ base⟩, hsub, fun _ => ?_⟩
  refine ⟨Set.univ, ⟨?_, fun _ _ _ => Set.subset_univ _⟩, fun A _ => (n_eq_one A).1,
    Set.univ, isOpen_univ, by simpa using subset_closure, fun A _ i => ?_⟩
  · have : (Set.univ : Set (OMA.S_mo_234054.Moduli 2 2)) = {Quot.mk _ base} := by
      ext x; simp [Subsingleton.elim x (Quot.mk _ base)]
    rw [this]
    exact isIrreducible_singleton
  · have := A.morphism i
    rw [(n_eq_one A).2 i] at this
    exact inj_of_deg1 _ this
