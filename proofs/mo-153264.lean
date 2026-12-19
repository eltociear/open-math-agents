import OMAStatements.S_mo_153264

namespace OMA.P_mo_153264
open OMA.S_mo_153264 Module

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (o : Twist G)

lemma w1 (a b : G) : o.w 1 a b = 1 := (o.norm a b).1
lemma w2 (a b : G) : o.w a 1 b = 1 := (o.norm a b).2.1
lemma w3 (a b : G) : o.w a b 1 = 1 := (o.norm a b).2.2

lemma w_ne (a b c : G) : o.w a b c ≠ 0 := by
  intro h
  have := o.unit a b c
  rw [h, norm_zero] at this
  exact zero_ne_one this

lemma theta_ne (g x y : G) : theta o g x y ≠ 0 := by
  unfold theta
  exact div_ne_zero (mul_ne_zero (w_ne o _ _ _) (w_ne o _ _ _)) (w_ne o _ _ _)

lemma conj_one (g : G) : conjBy g 1 = g := by simp [conjBy]

lemma conj_inj (g h x : G) : conjBy g x = conjBy h x ↔ g = h := by simp [conjBy]

lemma theta_one_l (g y : G) : theta o g 1 y = 1 := by
  simp [theta, conj_one, w1, w2]

lemma theta_one_r (g x : G) : theta o g x 1 = 1 := by
  simp [theta, w2, w3]

lemma gamma_one_l (a b : G) : gamma o 1 a b = 1 := by
  simp [gamma, w1, w2, w3]

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Act G V}

lemma dl (hD : DPR o D) (g h x : G) : D g 1 * D h x = if h = g then D g x else 0 := by
  rw [hD.2, conj_one, theta_one_l, one_smul, one_mul]

lemma dr (hD : DPR o D) (g h x : G) : D h x * D g 1 = if g = conjBy h x then D h x else 0 := by
  rw [hD.2, theta_one_r, one_smul, mul_one]

lemma pt (hD : DPR o D) (g x : G) : sector D g * move D x = D g x := by
  simp only [sector, move, Finset.mul_sum, dl o hD]
  simp

lemma tp (hD : DPR o D) (g x : G) : move D x * sector D (conjBy g x) = D g x := by
  simp only [sector, move, Finset.sum_mul, dr o hD, conj_inj]
  simp

lemma dt (hD : DPR o D) (g x y : G) : D g x * move D y = theta o g x y • D g (x * y) := by
  simp only [move, Finset.mul_sum, hD.2]
  simp

lemma tt (hD : DPR o D) (x y : G) :
    move D x * move D y = ∑ g, theta o g x y • D g (x * y) := by
  conv_lhs => rw [move, Finset.sum_mul]
  simp only [dt o hD]

lemma diag (hD : DPR o D) (c c' : G → ℂ) :
    (∑ g, c g • D g 1) * (∑ h, c' h • D h 1) = ∑ g, (c g * c' g) • D g 1 := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, dl o hD, smul_ite, smul_zero]
  simp

lemma diag_inv (hD : DPR o D) (c : G → ℂ) (hc : ∀ g, c g ≠ 0) :
    (∑ g, c g • D g 1) * (∑ h, (c h)⁻¹ • D h 1) = 1 := by
  rw [diag o hD]
  simp only [mul_inv_cancel₀ (hc _), one_smul]
  exact hD.1

lemma diag_inv' (hD : DPR o D) (c : G → ℂ) (hc : ∀ g, c g ≠ 0) :
    (∑ g, (c g)⁻¹ • D g 1) * (∑ h, c h • D h 1) = 1 := by
  rw [diag o hD]
  simp only [inv_mul_cancel₀ (hc _), one_smul]
  exact hD.1

lemma bij (hD : DPR o D) (x : G) : Function.Bijective (move D x) := by
  have hR : move D x * (move D x⁻¹ * ∑ h, (theta o h x x⁻¹)⁻¹ • D h 1) = 1 := by
    rw [← mul_assoc, tt o hD, mul_inv_cancel]
    exact diag_inv o hD _ (fun g => theta_ne o _ _ _)
  have hL : ((∑ h, (theta o h x⁻¹ x)⁻¹ • D h 1) * move D x⁻¹) * move D x = 1 := by
    rw [mul_assoc, tt o hD, inv_mul_cancel]
    exact diag_inv' o hD _ (fun g => theta_ne o _ _ _)
  constructor
  · intro a b hab
    have := congrArg (⇑((∑ h, (theta o h x⁻¹ x)⁻¹ • D h 1) * move D x⁻¹)) hab
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, hL] at this
  · intro b
    refine ⟨(move D x⁻¹ * ∑ h, (theta o h x x⁻¹)⁻¹ • D h 1) b, ?_⟩
    rw [← Module.End.mul_apply, hR, Module.End.one_apply]

lemma part1 (hD : DPR o D) : Bundle o (sector D) (move D) ∧ assemble (sector D) (move D) = D := by
  refine ⟨⟨hD.1, ?_, hD.1, bij o hD, ?_, ?_⟩, ?_⟩
  · intro g h
    simp only [sector]
    rw [dl o hD]
  · intro g x
    rw [pt o hD, tp o hD]
  · intro g x y
    rw [pt o hD, dt o hD, pt o hD]
  · funext g x
    exact pt o hD g x

lemma part2 (P T : G → End ℂ V) (hB : Bundle o P T) :
    DPR o (assemble P T) ∧ sector (assemble P T) = P ∧ move (assemble P T) = T := by
  obtain ⟨hs, hpp, h1, _, hc, hm⟩ := hB
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [assemble, h1, mul_one]
    exact hs
  · intro g x h y
    simp only [assemble]
    have e : P g * T x * (P h * T y) = T x * (P (conjBy g x) * P h) * T y := by
      rw [hc]; simp only [mul_assoc]
    rw [e, hpp]
    split_ifs with hh
    · rw [← hc, hm]
    · simp
  · funext g
    simp [sector, assemble, h1]
  · funext x
    simp only [move, assemble, ← Finset.sum_mul, hs, one_mul]

end

section
variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {D : Act G U} {E : Act G V} {H : Act G W}

lemma sd {X : Type} [AddCommGroup X] [Module ℂ X] {D : Act G X} (hD : DPR o D)
    (a x : G) (u : X) : sector D a (move D x u) = D a x u := by
  rw [← Module.End.mul_apply, pt o hD]

lemma sd2 {X : Type} [AddCommGroup X] [Module ℂ X] {D : Act G X} (hD : DPR o D)
    (b a x : G) (u : X) : sector D b (D a x u) = if a = b then D a x u else 0 := by
  rw [← Module.End.mul_apply, sector, dl o hD]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma part3 (hD : DPR o D) (hE : DPR o E) (hH : DPR o H) (L : U →ₗ[ℂ] V →ₗ[ℂ] W) :
    Fusion o D E H L ↔ Orbifold o D E H L := by
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · intro g u v
      rw [sector, hF]
      simp [gamma_one_l, sector]
    · intro x u v
      simp only [sd o hD, sd o hE]
      rw [move, LinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun g _ => hF g x u v)
  · rintro ⟨hs, hmv⟩ g x u v
    rw [← pt o hH, Module.End.mul_apply, hmv]
    simp only [sd o hD, sd o hE, map_sum, map_smul]
    have key : ∀ g' a, sector H g (L (D a x u) (E (a⁻¹ * g') x v)) =
        if g' = g then L (D a x u) (E (a⁻¹ * g) x v) else 0 := by
      intro g' a
      rw [hs, Finset.sum_eq_single a]
      · simp only [sd2 o hD, sd2 o hE, if_true]
        by_cases hg : g' = g
        · subst hg; simp
        · rw [if_neg (by simpa using hg), if_neg hg, map_zero]
      · intro b _ hb
        rw [sd2 o hD, if_neg (Ne.symm hb), map_zero, LinearMap.zero_apply]
      · simp
    simp only [key, smul_ite, smul_zero]
    rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
end

end OMA.P_mo_153264

/-- Using the twisted relations (theta and gamma are 1 when an argument is 1), D g x = D g 1 * move D x, the bundle axioms are checked directly, move D x is invertible by explicit diagonal inverses, and the sums in fusion/orbifold collapse via orthogonality of the sector projections. -/
theorem OMA.solution : type_of% @OMA.S_mo_153264.main := by
  intro K _ _ _ w A B C _ _ _ _ _ _ _
  refine ⟨fun D hD => OMA.P_mo_153264.part1 w hD, fun P T hB => OMA.P_mo_153264.part2 w P T hB, ?_⟩
  intro D E H hD hE hH L
  exact OMA.P_mo_153264.part3 w hD hE hH L
