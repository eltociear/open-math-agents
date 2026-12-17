import OMAStatements.S_mo_485050
import Mathlib

namespace OMA.P_mo_485050
open OMA.S_mo_485050

instance grp (G : GroupData) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

theorem mul_eq (G : GroupData) (a b : G.Carrier) : G.mul a b = a * b := rfl
theorem inv_eq (G : GroupData) (a : G.Carrier) : G.inv a = a⁻¹ := rfl
theorem one_eq (G : GroupData) : G.one = 1 := rfl

theorem conj_iff (G : GroupData) (H₁ H₂ : G.Carrier → Prop) :
    Conjugate G H₁ H₂ ↔ ∃ g : G.Carrier, ∀ x, H₁ x ↔ H₂ (g⁻¹ * (x * g)) := Iff.rfl

theorem conj_refl' (G : GroupData) (H₁ H₂ : G.Carrier → Prop) (h : ∀ x, H₁ x ↔ H₂ x) :
    Conjugate G H₁ H₂ := by
  rw [conj_iff]; exact ⟨1, fun x => by simpa using h x⟩

theorem conj_symm (G : GroupData) (H₁ H₂ : G.Carrier → Prop) (h : Conjugate G H₁ H₂) :
    Conjugate G H₂ H₁ := by
  rw [conj_iff] at h ⊢
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, fun y => ?_⟩
  have e : g⁻¹ * ((g⁻¹⁻¹ * (y * g⁻¹)) * g) = y := by group
  rw [hg, e]

theorem conj_trans (G : GroupData) (H₁ H₂ H₃ : G.Carrier → Prop) (h : Conjugate G H₁ H₂)
    (h' : Conjugate G H₂ H₃) : Conjugate G H₁ H₃ := by
  rw [conj_iff] at h h' ⊢
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨g * k, fun x => ?_⟩
  have e : k⁻¹ * ((g⁻¹ * (x * g)) * k) = (g * k)⁻¹ * (x * (g * k)) := by group
  rw [hg, hk, e]

theorem act_mul' {G : GroupData} (A : GroupAction G) (g h : G.Carrier) (p : A.Space) :
    A.act (g * h) p = A.act g (A.act h p) := A.act_mul g h p

theorem act_one' {G : GroupData} (A : GroupAction G) (p : A.Space) :
    A.act 1 p = p := A.act_one p

theorem stab_conj {G : GroupData} (A : GroupAction G) (g : G.Carrier) (p : A.Space) :
    Conjugate G (Stab A (A.act g p)) (Stab A p) := by
  rw [conj_iff]
  refine ⟨g, fun x => ?_⟩
  simp only [Stab]
  constructor
  · intro hx
    rw [act_mul', act_mul', hx, ← act_mul', inv_mul_cancel, act_one']
  · intro hx
    have e : x * g = g * (g⁻¹ * (x * g)) := by group
    rw [← act_mul', e, act_mul', hx]

theorem stratum_act {G : GroupData} (A : GroupAction G) (E : G.Carrier → Prop) (g : G.Carrier)
    (p : A.Space) : OrbitStratum A E (A.act g p) ↔ OrbitStratum A E p := by
  unfold OrbitStratum
  constructor
  · intro h; exact conj_trans _ _ _ _ (conj_symm _ _ _ (stab_conj A g p)) h
  · intro h; exact conj_trans _ _ _ _ (stab_conj A g p) h

theorem rigid (G : GroupData) (H K : G.Carrier → Prop) (hH : IsFiniteSub G H)
    (hKH : ∀ x, K x → H x) : Conjugate G K H ↔ ∀ x, K x ↔ H x := by
  constructor
  · intro hc
    rw [conj_iff] at hc
    obtain ⟨g, hg⟩ := hc
    obtain ⟨n, toFin, ofFin, h1, h2⟩ := hH
    haveI : Fintype {x // H x} :=
      Fintype.ofEquiv (Fin n) ⟨ofFin, toFin, h2, h1⟩
    have mem : ∀ x, H x → K (g * x * g⁻¹) := by
      intro x hx
      rw [hg]
      have e : g⁻¹ * (g * x * g⁻¹ * g) = x := by group
      rw [e]; exact hx
    let f : {x // H x} → {x // H x} := fun x => ⟨g * x.1 * g⁻¹, hKH _ (mem _ x.2)⟩
    have finj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have := congrArg Subtype.val hab
      simpa [f] using this
    have fsurj := Finite.injective_iff_surjective.mp finj
    intro y
    refine ⟨hKH y, fun hy => ?_⟩
    obtain ⟨x, hx⟩ := fsurj ⟨y, hy⟩
    have := congrArg Subtype.val hx
    simp only [f] at this
    rw [← this]; exact mem _ x.2
  · intro h; exact conj_refl' G K H h

end OMA.P_mo_485050

open OMA.S_mo_485050 OMA.P_mo_485050 in
/-- Turn GroupData into a Mathlib group; conjugacy is an equivalence, stabilizers of translates are conjugate, and an injective conjugation map on a finite subset is onto. -/
theorem OMA.solution : type_of% @OMA.S_mo_485050.main := by
  refine ⟨fun G A E g p => stratum_act A E g p, ?_, ?_, fun G H K hH hKH => rigid G H K hH hKH, ?_⟩
  · intro G A E₁ E₂
    refine ⟨fun hc p => ⟨fun h => conj_trans _ _ _ _ h hc,
      fun h => conj_trans _ _ _ _ h (conj_symm _ _ _ hc)⟩, fun hc p ⟨h1, h2⟩ => hc ?_⟩
    exact conj_trans _ _ _ _ (conj_symm _ _ _ h1) h2
  · intro G A D hfin p
    have hz : ∀ q, D.orbitDim q = D.dimG := by
      intro q
      have := D.orbit_stabilizer_dim q
      rw [D.finite_stab_dim_zero q (hfin q)] at this
      omega
    refine ⟨hz p, D.closed_of_minimal_dim p fun q hq => ?_⟩
    rw [hz, hz] at hq; exact lt_irrefl _ hq
  · intro G A E hfin p hE S
    have key : ∀ s : S.Slice, OrbitStratum A E (S.embed s) ↔ FixedLocus S.rep (S.chart s) := by
      intro s
      unfold FixedLocus
      constructor
      · intro hs h hh
        have hc : Conjugate G (Stab A (S.embed s)) (Stab A p) :=
          conj_trans _ _ _ _ hs (conj_symm _ _ _ hE)
        have := (rigid G (Stab A p) (Stab A (S.embed s)) (hfin p) (S.stab_subset s)).1 hc
        exact (S.chart_stab s h hh).1 ((this h).2 hh)
      · intro hfix
        have hc : Conjugate G (Stab A (S.embed s)) (Stab A p) :=
          conj_refl' _ _ _ fun x => ⟨S.stab_subset s x, fun hx => (S.chart_stab s x hx).2 (hfix x hx)⟩
        exact conj_trans _ _ _ _ hc hE
    have key2 : ∀ (g : G.Carrier) (s : S.Slice),
        OrbitStratum A E (A.act g (S.embed s)) ↔ FixedLocus S.rep (S.chart s) := by
      intro g s; rw [stratum_act]; exact key s
    refine ⟨⟨FixedLocus S.rep, ⟨?_, ?_, ?_⟩, key2⟩, key2⟩
    · intro h hh; exact S.rep.act_zero h hh
    · intro u v hu hv h hh; rw [S.rep.act_add h hh, hu h hh, hv h hh]
    · intro c v hv h hh; rw [S.rep.act_smul h hh, hv h hh]
