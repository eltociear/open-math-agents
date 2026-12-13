import OMAStatements.S_mo_451883
import Mathlib

namespace OMA.P_mo_451883
open OMA.S_mo_451883

lemma hom1 {X Y : Type} [Group X] [Group Y] (f : X → Y)
    (h : ∀ a b, f (a * b) = f a * f b) : f 1 = 1 := by
  have := h 1 1
  rw [mul_one] at this
  simpa using this

lemma homInv {X Y : Type} [Group X] [Group Y] (f : X → Y)
    (h : ∀ a b, f (a * b) = f a * f b) (x : X) : f x⁻¹ = (f x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h, inv_mul_cancel, hom1 f h])

lemma addf_nsmul {A : Type} [AddCommGroup A] (f : A → A)
    (hf : ∀ a b, f (a + b) = f a + f b) (n : ℕ) (a : A) : f (n • a) = n • f a :=
  map_nsmul (AddMonoidHom.mk' f hf) n a

lemma addf_neg {A : Type} [AddCommGroup A] (f : A → A)
    (hf : ∀ a b, f (a + b) = f a + f b) (a : A) : f (-a) = -f a :=
  map_neg (AddMonoidHom.mk' f hf) a

lemma addf_sum {A G : Type} [AddCommGroup A] [Fintype G] (f : A → A)
    (hf : ∀ a b, f (a + b) = f a + f b) (u : G → A) : f (∑ g, u g) = ∑ g, f (u g) :=
  map_sum (AddMonoidHom.mk' f hf) u Finset.univ

lemma core {G A E R : Type} [Group G] [AddCommGroup A] [Group E] [Group R]
      (actA : G → A → A) (actE : G → E → E) (actR : G → R → R)
      (ι : A → E) (π : E → R) (s : R → E)
      (hExt : IsEquivExt actA actE actR ι π) (hs : IsSplitting π s) :
      ∃ (rho : R → A → A) (c : G → R → A),
        (∀ r a, ι (rho r a) = s r * ι a * (s r)⁻¹) ∧
        (∀ h r, ι (c h r) = actE h (s r) * (s (actR h r))⁻¹) ∧
        IsAddGroupAct rho ∧
        (∀ h r₁ r₂, c h (r₁ * r₂) = c h r₁ + rho (actR h r₁) (c h r₂)) ∧
        (∀ h₁ h₂ r, c (h₁ * h₂) r = actA h₁ (c h₂ r) + c h₁ (actR h₂ r)) ∧
        ((∃ s' : R → E, IsEquivSplitting actE actR π s') ↔
          (∃ d : R → A, IsOneCocycle rho d ∧
            ∀ h r, c h r = d (actR h r) - actA h (d r))) := by
  obtain ⟨hA, hE, hR, hι, hinj, hπ, hker, hιeq, hπeq⟩ := hExt
  have πι : ∀ a, π (ι a) = 1 := fun a => (hker _).2 ⟨a, rfl⟩
  have πinv : ∀ x, π x⁻¹ = (π x)⁻¹ := homInv π hπ
  have s1 : s 1 = 1 := hom1 s hs.1
  have hEmul := hE.2.2
  have hEinv : ∀ g x, actE g x⁻¹ = (actE g x)⁻¹ := fun g x => homInv (actE g) (hE.2.2 g) x
  have ex1 : ∀ r a, ∃ a', ι a' = s r * ι a * (s r)⁻¹ := fun r a =>
    (hker _).1 (by rw [hπ, hπ, πι, mul_one, πinv, mul_inv_cancel])
  have ex2 : ∀ h r, ∃ a', ι a' = actE h (s r) * (s (actR h r))⁻¹ := fun h r =>
    (hker _).1 (by rw [hπ, πinv, hπeq, hs.2, hs.2, mul_inv_cancel])
  choose rho hrho using ex1
  choose c hc using ex2
  refine ⟨rho, c, hrho, hc, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a
    apply hinj
    rw [hrho, s1]
    group
  · intro r₁ r₂ a
    apply hinj
    simp only [hrho, hs.1]
    group
  · intro r a b
    apply hinj
    simp only [hrho, hι]
    group
  · intro h r₁ r₂
    apply hinj
    simp only [hc, hrho, hι, hs.1, hEmul, hR.2.2]
    group
  · intro h₁ h₂ r
    apply hinj
    simp only [hc, hι, hιeq, hE.2.1, hR.2.1, hEmul, hEinv]
    group
  · rintro ⟨s', ⟨hs'1, hs'2⟩, hs'eq⟩
    have ex3 : ∀ r, ∃ a, ι a = s' r * (s r)⁻¹ := fun r =>
      (hker _).1 (by rw [hπ, πinv, hs'2, hs.2, mul_inv_cancel])
    choose d hd using ex3
    refine ⟨d, ?_, ?_⟩
    · intro r₁ r₂
      apply hinj
      simp only [hd, hι, hrho, hs.1, hs'1]
      group
    · intro h r
      rw [eq_sub_iff_add_eq, add_comm]
      apply hinj
      simp only [hι, hιeq, hd, hc, hs'eq, hEmul, hEinv]
      group
  · rintro ⟨d, hd, hcd⟩
    refine ⟨fun r => ι (d r) * s r, ⟨?_, ?_⟩, ?_⟩
    · intro r₁ r₂
      show ι (d (r₁ * r₂)) * s (r₁ * r₂) = ι (d r₁) * s r₁ * (ι (d r₂) * s r₂)
      rw [hd r₁ r₂]
      simp only [hι, hrho, hs.1]
      group
    · intro r
      show π (ι (d r) * s r) = r
      rw [hπ, πι, one_mul, hs.2]
    · intro h r
      show ι (d (actR h r)) * s (actR h r) = actE h (ι (d r) * s r)
      have e : d (actR h r) = actA h (d r) + c h r := by rw [hcd h r]; abel
      rw [e]
      simp only [hι, hιeq, hc, hEmul]
      group

lemma part2 {G A E R : Type} [Group G] [Fintype G] [AddCommGroup A] [Group E] [Group R]
      (actA : G → A → A) (actE : G → E → E) (actR : G → R → R)
      (ι : A → E) (π : E → R) (s : R → E)
      (hExt : IsEquivExt actA actE actR ι π) (hs : IsSplitting π s)
      (hdiv : ∃ divG : A → A,
        (∀ a : A, Fintype.card G • divG a = a) ∧
        (∀ a : A, divG (Fintype.card G • a) = a)) :
      ∃ s' : R → E, IsEquivSplitting actE actR π s' := by
  obtain ⟨rho, c, hrho, hc, hrhoAct, hc1, hc2, hiff⟩ := core actA actE actR ι π s hExt hs
  obtain ⟨hA, hE, hR, hι, hinj, hπ, hker, hιeq, hπeq⟩ := hExt
  obtain ⟨divG, hd1, hd2⟩ := hdiv
  have hEmul := hE.2.2
  have hEinv : ∀ g x, actE g x⁻¹ = (actE g x)⁻¹ := fun g x => homInv (actE g) (hE.2.2 g) x
  -- divG is additive and commutes with additive maps
  have div_add : ∀ a b, divG (a + b) = divG a + divG b := by
    intro a b
    have := hd2 (divG a + divG b)
    rw [nsmul_add, hd1, hd1] at this
    exact this
  have div_neg : ∀ a, divG (-a) = -divG a := addf_neg divG div_add
  have div_comm : ∀ (f : A → A), (∀ a b, f (a + b) = f a + f b) →
      ∀ a, f (divG a) = divG (f a) := by
    intro f hf a
    have := hd2 (f (divG a))
    rw [← addf_nsmul f hf, hd1] at this
    exact this.symm
  -- rho is equivariant
  have rho_equiv : ∀ h r a, actA h (rho r a) = rho (actR h r) (actA h a) := by
    intro h r a
    apply hinj
    have e1 := hrho (actR h r) (actA h a)
    have e2 := hc h r
    have comm : ι (c h r) * ι (rho (actR h r) (actA h a))
        = ι (rho (actR h r) (actA h a)) * ι (c h r) := by
      rw [← hι, ← hι, add_comm]
    rw [hιeq, hrho, hEmul, hEmul, hEinv, ← hιeq]
    calc actE h (s r) * ι (actA h a) * (actE h (s r))⁻¹
        = (actE h (s r) * (s (actR h r))⁻¹) *
            (s (actR h r) * ι (actA h a) * (s (actR h r))⁻¹) *
            (actE h (s r) * (s (actR h r))⁻¹)⁻¹ := by group
      _ = ι (c h r) * ι (rho (actR h r) (actA h a)) * (ι (c h r))⁻¹ := by rw [e1, e2]
      _ = ι (rho (actR h r) (actA h a)) := by rw [comm]; group
  have hT1 : ∀ r₁ r₂, (∑ g : G, actA g⁻¹ (c g (r₁ * r₂)))
      = (∑ g : G, actA g⁻¹ (c g r₁)) + rho r₁ (∑ g : G, actA g⁻¹ (c g r₂)) := by
    intro r₁ r₂
    rw [addf_sum (rho r₁) (hrhoAct.2.2 r₁), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    rw [hc1, hA.2.2, rho_equiv, ← hR.2.1, inv_mul_cancel, hR.1]
  have hK : ∀ h r, actA h (∑ g : G, actA g⁻¹ (c g r))
      = Fintype.card G • c h r + ∑ g : G, actA g⁻¹ (c g (actR h r)) := by
    intro h r
    calc actA h (∑ g : G, actA g⁻¹ (c g r))
        = ∑ g : G, actA (h * g⁻¹) (c g r) := by
          rw [addf_sum (actA h) (hA.2.2 h)]
          apply Finset.sum_congr rfl
          intro g _
          rw [hA.2.1]
      _ = ∑ g : G, actA g⁻¹ (c (g * h) r) := by
          refine (Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => ?_)).symm
          show actA g⁻¹ (c (g * h) r) = actA (h * (g * h)⁻¹) (c (g * h) r)
          rw [mul_inv_rev, mul_inv_cancel_left]
      _ = ∑ g : G, (c h r + actA g⁻¹ (c g (actR h r))) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [hc2 g h r, hA.2.2, ← hA.2.1, inv_mul_cancel, hA.1]
      _ = Fintype.card G • c h r + ∑ g : G, actA g⁻¹ (c g (actR h r)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  apply hiff.2
  refine ⟨fun r => divG (-(∑ g : G, actA g⁻¹ (c g r))), ?_, ?_⟩
  · intro r₁ r₂
    show divG (-(∑ g : G, actA g⁻¹ (c g (r₁ * r₂))))
      = divG (-(∑ g : G, actA g⁻¹ (c g r₁))) + rho r₁ (divG (-(∑ g : G, actA g⁻¹ (c g r₂))))
    rw [hT1, div_comm (rho r₁) (hrhoAct.2.2 r₁), addf_neg (rho r₁) (hrhoAct.2.2 r₁),
      ← div_add]
    congr 1
    abel
  · intro h r
    show c h r = divG (-(∑ g : G, actA g⁻¹ (c g (actR h r))))
      - actA h (divG (-(∑ g : G, actA g⁻¹ (c g r))))
    rw [div_comm (actA h) (hA.2.2 h), addf_neg (actA h) (hA.2.2 h), hK, div_neg, div_neg,
      div_add, hd2]
    abel

lemma key : ∀ x : Multiplicative (ZMod 2 × ZMod 2),
    Multiplicative.ofAdd (Multiplicative.toAdd x).2 = Multiplicative.ofAdd (1 : ZMod 2) →
    x ≠ Multiplicative.ofAdd
      ((Multiplicative.toAdd x).1 +
        Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) * (Multiplicative.toAdd x).2,
        (Multiplicative.toAdd x).2) := by
  decide

lemma part3 : ∃ (G A E R : Type) (_ : Group G) (_ : AddCommGroup A) (_ : Group E) (_ : Group R)
      (actA : G → A → A) (actE : G → E → E) (actR : G → R → R)
      (ι : A → E) (π : E → R),
      IsEquivExt actA actE actR ι π ∧
      (∃ s : R → E, IsSplitting π s) ∧
      ¬ (∃ s' : R → E, IsEquivSplitting actE actR π s') := by
  refine ⟨Multiplicative (ZMod 2), ZMod 2, Multiplicative (ZMod 2 × ZMod 2),
    Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ a => a,
    fun h x => Multiplicative.ofAdd
      ((Multiplicative.toAdd x).1 + Multiplicative.toAdd h * (Multiplicative.toAdd x).2,
        (Multiplicative.toAdd x).2),
    fun _ r => r, fun a => Multiplicative.ofAdd (a, 0),
    fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ⟨?_, ?_, ?_⟩,
      ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · refine ⟨fun r => Multiplicative.ofAdd (0, Multiplicative.toAdd r), ?_, ?_⟩
    · decide
    · decide
  · rintro ⟨s', ⟨_, hπ'⟩, heq⟩
    exact key _ (hπ' (Multiplicative.ofAdd 1))
      (heq (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))

end OMA.P_mo_451883

/-- The obstruction cocycle is built by choice from exactness and all identities are checked after applying the injective `ι`; averaging `-(1/|G|) ∑ g⁻¹·c_g` trivialises it; the shear action of `ℤ/2` on `ℤ/2 × ℤ/2` is the counterexample. -/
theorem OMA.solution : type_of% @OMA.S_mo_451883.main :=
  ⟨fun actA actE actR ι π s hExt hs => OMA.P_mo_451883.core actA actE actR ι π s hExt hs,
   fun actA actE actR ι π s hExt hs hdiv =>
     OMA.P_mo_451883.part2 actA actE actR ι π s hExt hs hdiv,
   OMA.P_mo_451883.part3⟩
