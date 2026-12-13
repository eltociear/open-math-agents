import OMAStatements.S_mo_422316
import Mathlib

namespace OMA.P_mo_422316
open OMA.S_mo_422316

variable {V : Type} [AddCommGroup V] {U : Type} [CommGroup U] {B : V → V → U}

lemma B0l (h : IsBimult B) (w : V) : B 0 w = 1 := by
  have := h.1 0 0 w
  rw [add_zero] at this
  simpa using this

lemma B0r (h : IsBimult B) (w : V) : B w 0 = 1 := by
  have := h.2 w 0 0
  rw [add_zero] at this
  simpa using this

lemma Bnl (h : IsBimult B) (v w : V) : B (-v) w = (B v w)⁻¹ := by
  have := h.1 (-v) v w
  rw [neg_add_cancel, B0l h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

lemma Bnr (h : IsBimult B) (v w : V) : B v (-w) = (B v w)⁻¹ := by
  have := h.2 v (-w) w
  rw [neg_add_cancel, B0r h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

lemma sym {Λ : V → Prop} {q : V → U}
    (hq : ∀ l₁ l₂, Λ l₁ → Λ l₂ → q (l₁ + l₂) = q l₁ * q l₂ * B l₂ l₁)
    {l₁ l₂ : V} (h1 : Λ l₁) (h2 : Λ l₂) : B l₁ l₂ = B l₂ l₁ := by
  have e1 := hq l₁ l₂ h1 h2
  have e2 := hq l₂ l₁ h2 h1
  rw [add_comm, e1, mul_comm (q l₂) (q l₁)] at e2
  exact (mul_left_cancel e2).symm

lemma ksym {Λ : V → Prop} {x l : V} (hx : inKernelLattice Λ B x) (hl : Λ l) :
    B x l = B l x := mul_inv_eq_one.mp (hx l hl)

lemma tc (h : IsBimult B) (c₁ c₂ : U) (x y : V) :
    thetaComm B (c₁, x) (c₂, y) = (altForm B x y, 0) := by
  refine Prod.ext ?_ ?_
  · simp only [thetaComm, thetaMul, thetaInv, altForm, h.1, h.2, Bnl h, Bnr h]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [thetaComm, thetaMul, thetaInv]
    abel

lemma cd (h : IsBimult B) (c : U) (x y v : V) :
    cartierDescent B (fun w => c * B w y) x y v = altForm B x y := by
  simp only [cartierDescent, altForm, h.1]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

lemma cd1 (h : IsBimult B) (x y v : V) :
    cartierDescent B (fun w => B w y) x y v = altForm B x y := by
  simp only [cartierDescent, altForm, h.1]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

lemma stdBim (d : ℕ) : IsBimult (stdB d) := by
  constructor
  · intro v₁ v₂ w
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
    rw [← ofAdd_add]
    congr 1
    push_cast [Prod.fst_add]
    ring
  · intro v w₁ w₂
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
    rw [← ofAdd_add]
    congr 1
    push_cast [Prod.snd_add]
    ring

lemma stdB_r (d : ℕ) (v w : ℤ × ℤ) (hw : (d : ℤ) ∣ w.2) : stdB d v w = 1 := by
  unfold stdB
  rw [ofAdd_eq_one, CharP.intCast_eq_zero_iff (ZMod d) d]
  exact dvd_mul_of_dvd_right hw _

lemma stdB_l (d : ℕ) (v w : ℤ × ℤ) (hv : (d : ℤ) ∣ v.1) : stdB d v w = 1 := by
  unfold stdB
  rw [ofAdd_eq_one, CharP.intCast_eq_zero_iff (ZMod d) d]
  exact dvd_mul_of_dvd_left hv _

lemma altStd (d : ℕ) (x y : ℤ × ℤ) :
    altForm (stdB d) x y = Multiplicative.ofAdd (((x.1 * y.2 - y.1 * x.2 : ℤ)) : ZMod d) := by
  unfold altForm stdB
  rw [← ofAdd_neg, ← ofAdd_add]
  congr 1
  push_cast
  ring

lemma kerStd (d : ℕ) (x : ℤ × ℤ) :
    (∀ y, altForm (stdB d) x y = 1) ↔ ((d : ℤ) ∣ x.1 ∧ (d : ℤ) ∣ x.2) := by
  constructor
  · intro H
    constructor
    · have := H (0, 1)
      rw [altStd, ofAdd_eq_one, CharP.intCast_eq_zero_iff (ZMod d) d] at this
      simpa using this
    · have := H (1, 0)
      rw [altStd, ofAdd_eq_one, CharP.intCast_eq_zero_iff (ZMod d) d] at this
      simpa using this
  · rintro ⟨h1, h2⟩ y
    rw [altStd, ofAdd_eq_one, CharP.intCast_eq_zero_iff (ZMod d) d]
    exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

lemma part1 (Λ : V → Prop) (B : V → V → U) (q : V → U) (h : IsBimult B)
    (hq : ∀ l₁ l₂, Λ l₁ → Λ l₂ → q (l₁ + l₂) = q l₁ * q l₂ * B l₂ l₁) :
    IsFactorOfAutomorphy Λ (ahFactor B q) ∧
      (∀ l₁ l₂, Λ l₁ → Λ l₂ → altForm B l₁ l₂ = 1) ∧
      IsLattice (inKernelLattice Λ B) ∧
      (∀ x : V,
        IsBundleIso Λ (ahFactor B q) (translateFactor x (ahFactor B q)) (fun v => B v x) ↔
          inKernelLattice Λ B x) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro l₁ l₂ v h1 h2
    simp only [ahFactor, hq l₁ l₂ h1 h2, h.1, h.2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel
  · intro l₁ l₂ h1 h2
    unfold altForm
    rw [sym hq h1 h2, mul_inv_cancel]
  · intro l _
    unfold altForm
    rw [B0l h, B0r h, inv_one, mul_one]
  · intro x y hx hy l hl
    unfold altForm
    rw [h.1, h.2, ksym hx hl, ksym hy hl, mul_inv_cancel]
  · intro x hx l hl
    unfold altForm
    rw [Bnl h, Bnr h, ksym hx hl, inv_inv, inv_mul_cancel]
  · intro x
    constructor
    · intro H l hl
      have e := H l 0 hl
      simp only [ahFactor, translateFactor, zero_add, B0l h, mul_one] at e
      unfold altForm
      rw [mul_inv_eq_one]
      rw [mul_comm] at e
      exact (mul_left_cancel e).symm
    · intro hx l v hl
      simp only [ahFactor, translateFactor, h.1]
      rw [ksym hx hl]
      apply Additive.ofMul.injective
      simp only [ofMul_mul]
      abel

lemma part2 (Λ : V → Prop) (B : V → V → U) (q : V → U) (h : IsBimult B)
    (hq : ∀ l₁ l₂, Λ l₁ → Λ l₂ → q (l₁ + l₂) = q l₁ * q l₂ * B l₂ l₁) :
    (∀ c₁ c₂ x₁ x₂ v,
        (c₂ * B (v + x₁) x₂) * (c₁ * B v x₁) =
          (thetaMul B (c₁, x₁) (c₂, x₂)).1 * B v (thetaMul B (c₁, x₁) (c₂, x₂)).2) ∧
      (∀ g₁ g₂ g₃, thetaMul B (thetaMul B g₁ g₂) g₃ = thetaMul B g₁ (thetaMul B g₂ g₃)) ∧
      (∀ g, thetaMul B (1, 0) g = g ∧ thetaMul B g (1, 0) = g) ∧
      (∀ g, thetaMul B g (thetaInv B g) = (1, 0) ∧ thetaMul B (thetaInv B g) g = (1, 0)) ∧
      (∀ l₁ l₂, Λ l₁ → Λ l₂ →
        thetaMul B (q l₁, l₁) (q l₂, l₂) = (q (l₁ + l₂), l₁ + l₂)) ∧
      (∀ l c x, Λ l → inKernelLattice Λ B x →
        thetaMul B (q l, l) (c, x) = thetaMul B (c, x) (q l, l)) ∧
      (∀ c₁ c₂ x y, thetaComm B (c₁, x) (c₂, y) = (altForm B x y, 0)) ∧
      (∀ x y l₁ l₂, inKernelLattice Λ B x → inKernelLattice Λ B y → Λ l₁ → Λ l₂ →
        altForm B (x + l₁) (y + l₂) = altForm B x y) ∧
      (∀ x y, altForm B x x = 1 ∧ altForm B y x = (altForm B x y)⁻¹) ∧
      (∀ x₁ x₂ y, altForm B (x₁ + x₂) y = altForm B x₁ y * altForm B x₂ y) ∧
      (∀ x y₁ y₂, altForm B x (y₁ + y₂) = altForm B x y₁ * altForm B x y₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, tc h, ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ x₁ x₂ v
    simp only [thetaMul, h.1, h.2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel
  · rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ ⟨c₃, x₃⟩
    refine Prod.ext ?_ ?_
    · simp only [thetaMul, h.1, h.2]
      apply Additive.ofMul.injective
      simp only [ofMul_mul]
      abel
    · simp only [thetaMul]
      abel
  · rintro ⟨c, x⟩
    constructor
    · refine Prod.ext ?_ ?_
      · simp only [thetaMul, B0l h, one_mul, mul_one]
      · simp only [thetaMul, zero_add]
    · refine Prod.ext ?_ ?_
      · simp only [thetaMul, B0r h, mul_one]
      · simp only [thetaMul, add_zero]
  · rintro ⟨c, x⟩
    constructor
    · refine Prod.ext ?_ ?_
      · simp only [thetaMul, thetaInv, Bnr h]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_one]
        abel
      · simp only [thetaMul, thetaInv]
        abel
    · refine Prod.ext ?_ ?_
      · simp only [thetaMul, thetaInv, Bnl h]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_one]
        abel
      · simp only [thetaMul, thetaInv]
        abel
  · intro l₁ l₂ h1 h2
    refine Prod.ext ?_ rfl
    simp only [thetaMul]
    rw [hq l₁ l₂ h1 h2, sym hq h1 h2]
  · intro l c x hl hx
    refine Prod.ext ?_ ?_
    · simp only [thetaMul]
      rw [ksym hx hl]
      apply Additive.ofMul.injective
      simp only [ofMul_mul]
      abel
    · simp only [thetaMul]
      abel
  · intro x y l₁ l₂ hx hy h1 h2
    simp only [altForm, h.1, h.2]
    rw [ksym hx h2, ksym hy h1, sym hq h1 h2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · intro x y
    constructor
    · unfold altForm
      rw [mul_inv_cancel]
    · unfold altForm
      rw [mul_inv_rev, inv_inv]
  · intro x₁ x₂ y
    simp only [altForm, h.1, h.2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · intro x y₁ y₂
    simp only [altForm, h.1, h.2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

lemma part3 (Λ : V → Prop) (B : V → V → U) (h : IsBimult B) :
    (∀ y, inKernelLattice Λ B y →
        IsBundleIso Λ (fun _ _ => 1) (fun l _ => B y l) (fun v => B v y) ∧
        ∀ c x v,
          cartierDescent B (fun w => c * B w y) x y v = (thetaComm B (1, x) (1, y)).1 ∧
          cartierDescent B (fun w => c * B w y) x y v = altForm B x y) ∧
      (∀ x₁ x₂,
        (∀ y, inKernelLattice Λ B y →
          cartierDescent B (fun v => B v y) x₁ y 0 = cartierDescent B (fun v => B v y) x₂ y 0) ↔
        (∀ y, inKernelLattice Λ B y →
          (thetaComm B (1, x₁) (1, y)).1 = (thetaComm B (1, x₂) (1, y)).1)) ∧
      (∀ x,
        (∀ y, inKernelLattice Λ B y → cartierDescent B (fun v => B v y) x y 0 = 1) ↔
        (∀ g₂ : U × V, inKernelLattice Λ B g₂.2 → thetaComm B (1, x) g₂ = (1, 0))) ∧
      (∀ (n : ℕ),
        IsBimult (fun v w => (B v w) ^ n) ∧
        ∀ x y, altForm (fun v w => (B v w) ^ n) x y = (altForm B x y) ^ n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    constructor
    · intro l v hl
      show B (v + l) y * 1 = B y l * B v y
      rw [h.1, ksym hy hl, mul_one, mul_comm]
    · intro c x v
      rw [cd h, tc h]
      exact ⟨rfl, rfl⟩
  · intro x₁ x₂
    constructor
    · intro H y hy
      have := H y hy
      rw [cd1 h, cd1 h] at this
      rw [tc h, tc h]
      exact this
    · intro H y hy
      have := H y hy
      rw [tc h, tc h] at this
      rw [cd1 h, cd1 h]
      exact this
  · intro x
    constructor
    · rintro H ⟨c, y⟩ hy
      have := H y hy
      rw [cd1 h] at this
      rw [tc h, this]
    · intro H y hy
      have := H (1, y) hy
      rw [tc h] at this
      rw [cd1 h]
      exact congrArg Prod.fst this
  · intro n
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v₁ v₂ w
      show B (v₁ + v₂) w ^ n = B v₁ w ^ n * B v₂ w ^ n
      rw [h.1, mul_pow]
    · intro v w₁ w₂
      show B v (w₁ + w₂) ^ n = B v w₁ ^ n * B v w₂ ^ n
      rw [h.2, mul_pow]
    · intro x y
      show B x y ^ n * (B y x ^ n)⁻¹ = (B x y * (B y x)⁻¹) ^ n
      rw [mul_pow, inv_pow]

lemma part4 (d : ℕ) :
      let Λd : ℤ × ℤ → Prop := fun v => (d : ℤ) ∣ v.1 ∧ (d : ℤ) ∣ v.2
      IsLattice Λd ∧
      IsBimult (stdB d) ∧
      (∀ l₁ l₂, Λd l₁ → Λd l₂ →
        (1 : Multiplicative (ZMod d)) = 1 * 1 * stdB d l₂ l₁) ∧
      (∀ x, inKernelLattice Λd (stdB d) x) ∧
      (∀ x, (∀ y, cartierDescent (stdB d) (fun v => stdB d v y) x y (0, 0) = 1) ↔ Λd x) ∧
      (∀ x, (∀ y, (thetaComm (stdB d) (1, x) (1, y)).1 = 1) ↔ Λd x) ∧
      (∀ χ : ℤ × ℤ → Multiplicative (ZMod d),
        (∀ v w, χ (v + w) = χ v * χ w) →
        ∃ x : ℤ × ℤ, ∀ y : ℤ × ℤ,
          cartierDescent (stdB d) (fun v => stdB d v y) x y (0, 0) = χ y ∧
          (thetaComm (stdB d) (1, x) (1, y)).1 = χ y) := by
  intro Λd
  have e : ∀ x y, cartierDescent (stdB d) (fun v => stdB d v y) x y (0, 0)
      = altForm (stdB d) x y := fun x y => cd1 (stdBim d) x y _
  have e2 : ∀ x y, (thetaComm (stdB d) (1, x) (1, y)).1 = altForm (stdB d) x y :=
    fun x y => by rw [tc (stdBim d)]
  refine ⟨⟨?_, ?_, ?_⟩, stdBim d, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨dvd_zero _, dvd_zero _⟩
  · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨dvd_add h1 h3, dvd_add h2 h4⟩
  · rintro x ⟨h1, h2⟩
    exact ⟨(dvd_neg).mpr h1, (dvd_neg).mpr h2⟩
  · rintro l₁ l₂ ⟨_, h2⟩ _
    rw [stdB_r d l₂ l₁ h2, mul_one, mul_one]
  · rintro x l ⟨h1, h2⟩
    unfold altForm
    rw [stdB_r d x l h2, stdB_l d l x h1, inv_one, mul_one]
  · intro x
    simp only [e]
    exact kerStd d x
  · intro x
    simp only [e2]
    exact kerStd d x
  · intro χ hχ
    let f : ℤ × ℤ →+ ZMod d := AddMonoidHom.mk' (fun v => Multiplicative.toAdd (χ v))
      (fun v w => by rw [hχ]; rfl)
    have key : ∀ y : ℤ × ℤ, f y = (y.1 : ZMod d) * f (1, 0) + (y.2 : ZMod d) * f (0, 1) := by
      intro y
      have hy : y = y.1 • ((1 : ℤ), (0 : ℤ)) + y.2 • ((0 : ℤ), (1 : ℤ)) := by
        ext <;> simp
      conv_lhs => rw [hy]
      rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    obtain ⟨x1, hx1⟩ := ZMod.intCast_surjective (f (0, 1))
    obtain ⟨x2, hx2⟩ := ZMod.intCast_surjective (-(f (1, 0)))
    refine ⟨(x1, x2), fun y => ?_⟩
    have main : altForm (stdB d) (x1, x2) y = χ y := by
      rw [altStd]
      show Multiplicative.ofAdd _ = Multiplicative.ofAdd (f y)
      congr 1
      rw [key]
      push_cast
      rw [hx1, hx2]
      ring
    rw [e, e2]
    exact ⟨main, main⟩

end OMA.P_mo_422316

/-- Every clause is unfolded and reduced to an identity in a commutative group (checked additively by `abel`); the type-`d` example uses divisibility in `ZMod d`. -/
theorem OMA.solution : type_of% @OMA.S_mo_422316.main :=
  ⟨fun _ _ _ _ Λ B q h hq => OMA.P_mo_422316.part1 Λ B q h hq,
   fun _ _ _ _ Λ B q h hq => OMA.P_mo_422316.part2 Λ B q h hq,
   fun _ _ _ _ Λ B h => OMA.P_mo_422316.part3 Λ B h,
   fun d => OMA.P_mo_422316.part4 d⟩
