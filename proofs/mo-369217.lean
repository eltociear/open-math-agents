import OMAStatements.S_mo_369217
import Mathlib

namespace OMA.P_mo_369217
open OMA.S_mo_369217

theorem lc_const {G k : Type} [Group G] (c : k) :
    OMA.S_mo_369217.IsLocallyConstant (fun _ : G => c) :=
  ⟨⊤, inferInstance, Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance, fun _ _ _ => rfl⟩

theorem lc_inf {G k : Type} [Group G] {f₁ f₂ : G → k}
    (h₁ : OMA.S_mo_369217.IsLocallyConstant f₁) (h₂ : OMA.S_mo_369217.IsLocallyConstant f₂) :
    ∃ N : Subgroup G, N.Normal ∧ Finite (G ⧸ N) ∧
      (∀ g n, n ∈ N → f₁ (g * n) = f₁ g) ∧ (∀ g n, n ∈ N → f₂ (g * n) = f₂ g) := by
  obtain ⟨N₁, hN₁, hF₁, hf₁⟩ := h₁
  obtain ⟨N₂, hN₂, hF₂, hf₂⟩ := h₂
  have i1 : N₁.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hF₁
  have i2 : N₂.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hF₂
  exact ⟨N₁ ⊓ N₂, inferInstance, Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance,
    fun g n hn => hf₁ g n hn.1, fun g n hn => hf₂ g n hn.2⟩

theorem lc_subalg (G k : Type) [Group G] [Field k] :
    ∃ S : Subalgebra k (G → k), ∀ f : G → k, f ∈ S ↔ OMA.S_mo_369217.IsLocallyConstant f := by
  refine ⟨{ carrier := {f | OMA.S_mo_369217.IsLocallyConstant f}
            mul_mem' := ?_
            one_mem' := lc_const (1 : k)
            add_mem' := ?_
            zero_mem' := lc_const (0 : k)
            algebraMap_mem' := fun c => lc_const c }, fun f => Iff.rfl⟩
  · intro f₁ f₂ h₁ h₂
    obtain ⟨N, hN, hF, e₁, e₂⟩ := lc_inf h₁ h₂
    refine ⟨N, hN, hF, fun g n hn => ?_⟩
    show f₁ (g * n) * f₂ (g * n) = f₁ g * f₂ g
    rw [e₁ g n hn, e₂ g n hn]
  · intro f₁ f₂ h₁ h₂
    obtain ⟨N, hN, hF, e₁, e₂⟩ := lc_inf h₁ h₂
    refine ⟨N, hN, hF, fun g n hn => ?_⟩
    show f₁ (g * n) + f₂ (g * n) = f₁ g + f₂ g
    rw [e₁ g n hn, e₂ g n hn]

theorem lc_reg {G k : Type} [Group G] (h : G) (f : G → k)
    (hf : OMA.S_mo_369217.IsLocallyConstant f) :
    OMA.S_mo_369217.IsLocallyConstant (leftReg h f) ∧
      OMA.S_mo_369217.IsLocallyConstant (rightReg h f) := by
  obtain ⟨N, hN, hF, e⟩ := hf
  refine ⟨⟨N, hN, hF, fun g n hn => ?_⟩, ⟨N, hN, hF, fun g n hn => ?_⟩⟩
  · show f (h⁻¹ * (g * n)) = f (h⁻¹ * g)
    rw [← mul_assoc]
    exact e _ n hn
  · show f (g * n * h) = f (g * h)
    have e1 : g * n * h = g * h * (h⁻¹ * n * h) := by group
    rw [e1]
    exact e _ _ (by have := hN.conj_mem n hn h⁻¹; simpa using this)

theorem pb {Q₁ Q₂ k : Type} [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂] [Field k]
    (π : Q₂ →* Q₁) (hπ : Function.Surjective π) :
    ∃ c : ℕ, ∀ g : Q₁ → k, ∑ x : Q₂, g (π x) = (c : k) * ∑ y : Q₁, g y := by
  classical
  refine ⟨(Finset.univ.filter (fun x => π x = 1)).card, fun g => ?_⟩
  rw [← Finset.sum_fiberwise' Finset.univ π g, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul, MonoidHom.card_fiber_eq_of_mem_range π (hπ y) (hπ 1)]

theorem card_ne {Q k : Type} [Group Q] [Fintype Q] [Field k] [CharZero k] :
    (Fintype.card Q : k) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem inf_sum {Q₁ Q₂ k : Type} [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂] [Field k]
    [CharZero k] (π : Q₂ →* Q₁) (hπ : Function.Surjective π) (g : Q₁ → k) :
    (Fintype.card Q₂ : k)⁻¹ * ∑ x : Q₂, g (π x) = (Fintype.card Q₁ : k)⁻¹ * ∑ y : Q₁, g y := by
  obtain ⟨c, hc⟩ := pb (k := k) π hπ
  have hN : (Fintype.card Q₂ : k) = c * Fintype.card Q₁ := by
    have := hc (fun _ => 1)
    simpa [Finset.card_univ] using this
  have h1 : (Fintype.card Q₁ : k) ≠ 0 := card_ne
  have h2 : (Fintype.card Q₂ : k) ≠ 0 := card_ne
  have hc0 : (c : k) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hN
    exact h2 hN
  rw [hc g, hN]
  field_simp

theorem haar_one {Q k : Type} [Group Q] [Fintype Q] [Field k] [CharZero k] :
    haarAvg (fun _ : Q => (1 : k)) = 1 := by
  unfold haarAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ card_ne

theorem haar_left {Q k : Type} [Group Q] [Fintype Q] [Field k] (h : Q) (f : Q → k) :
    haarAvg (leftReg h f) = haarAvg f := by
  unfold haarAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun x => rfl)

theorem haar_right {Q k : Type} [Group Q] [Fintype Q] [Field k] (h : Q) (f : Q → k) :
    haarAvg (rightReg h f) = haarAvg f := by
  unfold haarAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun x => rfl)

theorem haar_inv {Q k : Type} [Group Q] [Fintype Q] [Field k] (f : Q → k) :
    haarAvg (fun x : Q => f x⁻¹) = haarAvg f := by
  unfold haarAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.inv Q) _ _ (fun x => rfl)

theorem conv_assoc {Q k : Type} [Group Q] [Fintype Q] [Field k] (f₁ f₂ f₃ : Q → k) :
    groupConv (groupConv f₁ f₂) f₃ = groupConv f₁ (groupConv f₂ f₃) := by
  funext x
  obtain ⟨c, hc⟩ : ∃ c : k, c = (Fintype.card Q : k)⁻¹ := ⟨_, rfl⟩
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, ((Fintype.card Q : k)⁻¹ * ∑ z : Q, f₁ z * f₂ (z⁻¹ * y)) *
      f₃ (y⁻¹ * x) = (Fintype.card Q : k)⁻¹ * ∑ z : Q, f₁ z * ((Fintype.card Q : k)⁻¹ *
      ∑ w : Q, f₂ w * f₃ (w⁻¹ * (z⁻¹ * x)))
  rw [← hc]
  congr 1
  have hL : ∀ y : Q, (c * ∑ z : Q, f₁ z * f₂ (z⁻¹ * y)) * f₃ (y⁻¹ * x) =
      ∑ z : Q, c * (f₁ z * f₂ (z⁻¹ * y) * f₃ (y⁻¹ * x)) := by
    intro y
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  have hR : ∀ z : Q, f₁ z * (c * ∑ w : Q, f₂ w * f₃ (w⁻¹ * (z⁻¹ * x))) =
      ∑ y : Q, c * (f₁ z * f₂ (z⁻¹ * y) * f₃ (y⁻¹ * x)) := by
    intro z
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft z) _ _ (fun w => ?_)
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, mul_assoc]
    ring
  calc (∑ y : Q, (c * ∑ z : Q, f₁ z * f₂ (z⁻¹ * y)) * f₃ (y⁻¹ * x))
      = ∑ y : Q, ∑ z : Q, c * (f₁ z * f₂ (z⁻¹ * y) * f₃ (y⁻¹ * x)) :=
        Finset.sum_congr rfl (fun y _ => hL y)
    _ = ∑ z : Q, ∑ y : Q, c * (f₁ z * f₂ (z⁻¹ * y) * f₃ (y⁻¹ * x)) := Finset.sum_comm
    _ = ∑ z : Q, f₁ z * (c * ∑ w : Q, f₂ w * f₃ (w⁻¹ * (z⁻¹ * x))) :=
        Finset.sum_congr rfl (fun z _ => (hR z).symm)

theorem conv_unit_left {Q k : Type} [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k]
    (f : Q → k) : groupConv convUnit f = f := by
  funext x
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, (if y = 1 then (Fintype.card Q : k) else 0) *
      f (y⁻¹ * x) = f x
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, inv_one, one_mul]
  rw [← mul_assoc, inv_mul_cancel₀ card_ne, one_mul]

theorem conv_unit_right {Q k : Type} [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k]
    (f : Q → k) : groupConv f convUnit = f := by
  funext x
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, f y *
      (if y⁻¹ * x = 1 then (Fintype.card Q : k) else 0) = f x
  simp only [mul_ite, mul_zero, inv_mul_eq_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ card_ne, one_mul]

theorem conv_left {Q k : Type} [Group Q] [Fintype Q] [Field k] (h : Q) (f₁ f₂ : Q → k) :
    leftReg h (groupConv f₁ f₂) = groupConv (leftReg h f₁) f₂ := by
  funext x
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * (h⁻¹ * x)) =
    (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ (h⁻¹ * y) * f₂ (y⁻¹ * x)
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun y => ?_)
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, mul_assoc]

theorem conv_right {Q k : Type} [Group Q] [Fintype Q] [Field k] (h : Q) (f₁ f₂ : Q → k) :
    rightReg h (groupConv f₁ f₂) = groupConv f₁ (rightReg h f₂) := by
  funext x
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * (x * h)) =
    (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * x * h)
  simp only [mul_assoc]

theorem conv_class {Q k : Type} [Group Q] [Fintype Q] [Field k] (f₁ f₂ : Q → k)
    (hcl : IsClassFn f₁) : groupConv f₁ f₂ = groupConv f₂ f₁ := by
  funext x
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * x) =
    (Fintype.card Q : k)⁻¹ * ∑ z : Q, f₂ z * f₁ (z⁻¹ * x)
  congr 1
  refine Fintype.sum_equiv ((Equiv.inv Q).trans (Equiv.mulRight x)) _ _ (fun y => ?_)
  show f₁ y * f₂ (y⁻¹ * x) = f₂ (y⁻¹ * x) * f₁ ((y⁻¹ * x)⁻¹ * x)
  have he : (y⁻¹ * x)⁻¹ * x = x⁻¹ * y * x⁻¹⁻¹ := by group
  rw [he, hcl x⁻¹ y, mul_comm]

theorem conv_scal {Q k : Type} [Group Q] [Fintype Q] [Field k] (d d' : k) (χ ψ : Q → k) :
    groupConv (plancherelIdem d χ) (plancherelIdem d' ψ) =
      fun x => d * d' * groupConv χ ψ x := by
  funext x
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, (d * χ y) * (d' * ψ (y⁻¹ * x)) =
    d * d' * ((Fintype.card Q : k)⁻¹ * ∑ y : Q, χ y * ψ (y⁻¹ * x))
  have e : (∑ y : Q, (d * χ y) * (d' * ψ (y⁻¹ * x))) = d * d' * ∑ y : Q, χ y * ψ (y⁻¹ * x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [e]
  ring

theorem class_idem {Q k : Type} [Group Q] [Field k] (d : k) (χ : Q → k) (hχ : IsClassFn χ) :
    IsClassFn (plancherelIdem d χ) := by
  intro h x
  show d * χ (h * x * h⁻¹) = d * χ x
  rw [hχ h x]

theorem conv_inf {Q₁ Q₂ k : Type} [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂] [Field k]
    [CharZero k] (π : Q₂ →* Q₁) (hπ : Function.Surjective π) (f₁ f₂ : Q₁ → k) :
    groupConv (f₁ ∘ π) (f₂ ∘ π) = (groupConv f₁ f₂) ∘ π := by
  funext x
  show (Fintype.card Q₂ : k)⁻¹ * ∑ y : Q₂, f₁ (π y) * f₂ (π (y⁻¹ * x)) =
    (Fintype.card Q₁ : k)⁻¹ * ∑ y : Q₁, f₁ y * f₂ (y⁻¹ * π x)
  rw [← inf_sum π hπ (fun y => f₁ y * f₂ (y⁻¹ * π x))]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul, map_inv]

end OMA.P_mo_369217

open OMA.S_mo_369217 OMA.P_mo_369217 in
/-- Locally constant functions are closed under the algebra operations by intersecting finite-index normal subgroups; all averaging and convolution identities follow by reindexing finite sums over the group, and inflation uses equal fibre cardinalities of a surjective homomorphism. -/
theorem OMA.solution : type_of% @OMA.S_mo_369217.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G k _ _
    refine ⟨lc_subalg G k, fun h f hf => lc_reg h f hf, fun x y f => ⟨?_, ?_, ?_⟩⟩
    · funext g; simp [leftReg, rightReg, mul_assoc]
    · funext g; simp [leftReg, mul_assoc]
    · funext g; simp [rightReg, mul_assoc]
  · intro Q₁ Q₂ k _ _ _ _ _ _ π hπ f
    exact inf_sum π hπ f
  · intro Q k _ _ _ _ h f
    exact ⟨haar_one, haar_left h f, haar_right h f, haar_inv f⟩
  · intro Q k _ _ _ _ _ h f₁ f₂ f₃
    exact ⟨conv_assoc f₁ f₂ f₃, conv_unit_left f₁, conv_unit_right f₁, conv_left h f₁ f₂,
      conv_right h f₁ f₂, fun hcl => conv_class f₁ f₂ hcl⟩
  · intro Q k _ _ _ d χ hd hχ hconv
    have hcl := class_idem d χ hχ
    refine ⟨?_, fun f => conv_class _ f hcl, fun h f => ⟨?_, conv_right h _ f⟩, ?_⟩
    · rw [conv_scal, hconv]
      funext x
      show d * d * (d⁻¹ * χ x) = d * χ x
      field_simp
    · rw [conv_class _ (leftReg h f) hcl, ← conv_left, conv_class _ f hcl]
    · intro d' ψ h0
      rw [conv_scal, h0]
      funext x
      show d * d' * 0 = 0
      ring
  · intro Q k ι _ _ _ _ _ _ d χ hsum
    have hy : ∀ y : Q, ∑ i : ι, d i * χ i y = convUnit y := by
      intro y
      have := congrFun hsum y
      simpa [Finset.sum_apply, plancherelIdem] using this
    refine ⟨fun f => ?_, fun h1 => ?_⟩
    · have h1 : ∀ i : ι, d i * haarAvg (fun y : Q => χ i y * f y⁻¹) =
          ∑ y : Q, (Fintype.card Q : k)⁻¹ * (d i * χ i y * f y⁻¹) := by
        intro i
        unfold haarAvg
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun y _ => by ring)
      have h2 : ∀ y : Q, ∑ i : ι, (Fintype.card Q : k)⁻¹ * (d i * χ i y * f y⁻¹) =
          (Fintype.card Q : k)⁻¹ * (convUnit y * f y⁻¹) := by
        intro y
        rw [← hy y, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm,
        Finset.sum_congr rfl (fun y _ => h2 y)]
      simp only [convUnit, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, inv_one]
      rw [← mul_assoc, inv_mul_cancel₀ card_ne, one_mul]
    · have := hy 1
      simp only [convUnit, if_true] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun i _ => by rw [h1 i])
  · intro Q₁ Q₂ k _ _ _ _ _ _ π hπ
    refine ⟨fun f₁ f₂ => conv_inf π hπ f₁ f₂, fun d χ h => ⟨?_, ?_⟩⟩
    · have e : plancherelIdem d (χ ∘ π) = (plancherelIdem d χ) ∘ π := rfl
      rw [e, conv_inf π hπ, h]
    · simp
