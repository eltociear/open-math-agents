import OMAStatements.S_mo_300649
import Mathlib

namespace OMA.P_mo_300649

lemma num_ne {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] (h2 : p ≠ 2) (h3 : p ≠ 3)
    (a b : ℕ) : ((2 ^ a * 3 ^ b : ℕ) : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p]
  intro h
  rcases (Nat.Prime.dvd_mul hp.out).mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h))
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (hp.out.dvd_of_dvd_pow h))

lemma two_ne {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] (h2 : p ≠ 2) :
    (2 : k) ≠ 0 := by
  rw [show (2 : k) = ((2 : ℕ) : k) by norm_num, Ne, CharP.cast_eq_zero_iff k p]
  intro h
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)

lemma jform {k : Type*} [Field k] (W : WeierstrassCurve k) [W.IsElliptic] :
    W.j = W.c₄ ^ 3 / W.Δ := by
  simp [WeierstrassCurve.j, div_eq_inv_mul]

lemma j_congr {k : Type*} [Field k] {W W' : WeierstrassCurve k} [hW : W.IsElliptic]
    (h' : W'.IsElliptic) (e : W' = W) : @WeierstrassCurve.j k _ W' h' = W.j := by
  subst e; rfl

end OMA.P_mo_300649

open OMA.P_mo_300649 Polynomial in
/-- Direct algebraic verification: ring identities with zeta^4 = -1, discriminant and c4
computations, explicit variable changes by square roots, and the parity argument for the
Hasse coefficient of (X^3 - X)^((p-1)/2). -/
theorem OMA.solution : type_of% @OMA.S_mo_300649.main := by
  intro k _ _ p hp _ hp4
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  have h2 : (2 : k) ≠ 0 := two_ne hp2
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z t
    have h4 : (4 : k) ≠ 0 := by
      rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    simp [h4]
  · obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) two_pos
    obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 4) (by norm_num)
    have hz0ne : z0 ≠ 0 := by rintro rfl; norm_num at hz0
    let c : Fin 4 → k := ![1, i, -1, -i]
    have hc4 : ∀ a, c a ^ 4 = 1 := by
      have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
      intro a; fin_cases a <;> simp [c] <;> (try linear_combination hi4) <;> (try norm_num)
    have hcinj : Function.Injective c := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [c] at hab ⊢ <;> apply h2 <;> grind
    let ζe : Fin 4 ↪ k := ⟨fun a => c a * z0, fun a b hab => hcinj (mul_right_cancel₀ hz0ne hab)⟩
    have hζe : ∀ a, ζe a ^ 4 = -1 := fun a => by
      show (c a * z0) ^ 4 = -1
      rw [mul_pow, hc4, hz0, one_mul]
    refine ⟨ζe, hζe, ?_⟩
    intro a b s w
    simp only [mul_pow, hζe]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro ζ hζ
    dsimp only
    have hΔ : ∀ u : k, (WeierstrassCurve.mk 0 (-12 * u ^ 6) 0 (48 * u ^ 3 * (u ^ 9 - u))
        (-64 * (u ^ 9 - u) ^ 2)).Δ = -1769472 * u ^ 4 * (u ^ 8 - 1) ^ 2 := by
      intro u
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hc4 : ∀ u : k, (WeierstrassCurve.mk 0 (-12 * u ^ 6) 0 (48 * u ^ 3 * (u ^ 9 - u))
        (-64 * (u ^ 9 - u) ^ 2)).c₄ = 2304 * u ^ 4 := by
      intro u
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    refine ⟨?_, ?_, hΔ, ?_, ?_⟩
    · intro u y z t
      have hh2 : (2 : k) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      simp only [div_eq_mul_inv]
      generalize (2 : k)⁻¹ = hh at hh2 ⊢
      linear_combination (t ^ 4 + y ^ 4) * hζ + (hh^2*(-2*t^4*u^4*ζ^4 - 2*t^4*ζ^4 + 8*t^3*u^4*ζ^3*z + 8*t^3*ζ^3*z - 12*t^2*u^4*ζ^2*z^2 - 12*t^2*ζ^2*z^2 + 8*t*u^4*ζ*z^3 + 8*t*ζ*z^3 - 2*u^4*z^4 - 2*z^4) + hh*(-t^4*u^4*ζ^4 + 5*t^4*ζ^4 + 4*t^3*u^4*ζ^3*z + 6*t^3*u^3*ζ^4*y - 14*t^3*ζ^3*z - 6*t^2*u^4*ζ^2*z^2 - 18*t^2*u^3*ζ^3*y*z + 12*t^2*ζ^2*z^2 + 4*t*u^4*ζ*z^3 + 18*t*u^3*ζ^2*y*z^2 - 2*t*ζ*z^3 - u^4*z^4 - 6*u^3*ζ*y*z^3 - z^4) - t^4*u^4*ζ^4 - 4*t^4*ζ^4 + 4*t^3*u^4*ζ^3*z + 3*t^3*u^3*ζ^4*y + 7*t^3*ζ^3*z - 6*t^2*u^4*ζ^2*z^2 - 9*t^2*u^3*ζ^3*y*z - 6*t^2*u^2*ζ^4*y^2 - 3*t^2*ζ^2*z^2 + 4*t*u^4*ζ*z^3 + 9*t*u^3*ζ^2*y*z^2 + 12*t*u^2*ζ^3*y^2*z + t*ζ*z^3 - u^4*z^4 - 3*u^3*ζ*y*z^3 - 6*u^2*ζ^2*y^2*z^2 - z^4) * hh2
    · intro u T₁ w hs hc
      have hst : (T₁ + u ^ 3) * (T₁ + u ^ 3)⁻¹ = 1 := mul_inv_cancel₀ hs
      generalize (T₁ + u ^ 3)⁻¹ = tt at hst ⊢
      linear_combination (16 * u ^ 2 * (u ^ 8 - 1) ^ 2 * tt ^ 3) * hc +
        (-16 * u ^ 2 * (u ^ 8 - 1) ^ 2 * (4 * T₁ ^ 2 * tt ^ 2 - 4 * T₁ * tt ^ 2 * u ^ 3 +
          4 * T₁ * tt + 4 * tt ^ 2 * u ^ 6 + tt ^ 2 * w ^ 2 - 8 * tt * u ^ 3 + 4)) * hst
    · intro hp3
      have hK : (1769472 : k) ≠ 0 := by
        have := num_ne (k := k) hp2 hp3 16 3
        norm_num at this; exact this
      have jpart : ∀ u : k, u ≠ 0 → u ^ 8 ≠ 1 →
          ∃ h : (WeierstrassCurve.mk 0 (-12 * u ^ 6) 0 (48 * u ^ 3 * (u ^ 9 - u))
            (-64 * (u ^ 9 - u) ^ 2)).IsElliptic,
          @WeierstrassCurve.j k _ _ h = -6912 * u ^ 8 / (u ^ 8 - 1) ^ 2 := by
        intro u hu hu8
        have h8 : u ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hu8
        have hne : -1769472 * u ^ 4 * (u ^ 8 - 1) ^ 2 ≠ 0 := by
          have : (-1769472 : k) ≠ 0 := neg_ne_zero.mpr hK
          positivity
        refine ⟨⟨by rw [hΔ]; exact isUnit_iff_ne_zero.mpr hne⟩, ?_⟩
        rw [jform, hΔ, hc4]
        field_simp
        ring
      refine ⟨jpart, ?_⟩
      obtain ⟨u₁, hu₁⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) (n := 8) (by norm_num)
      obtain ⟨u₂, hu₂⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 8) (by norm_num)
      have hu₁0 : u₁ ≠ 0 := by rintro rfl; norm_num at hu₁; exact h2 hu₁.symm
      have hu₂0 : u₂ ≠ 0 := by rintro rfl; norm_num at hu₂
      have hu₁8 : u₁ ^ 8 ≠ 1 := by rw [hu₁]; intro h; apply one_ne_zero (α := k); linear_combination h
      have hu₂8 : u₂ ^ 8 ≠ 1 := by rw [hu₂]; intro h; apply h2; linear_combination -h
      obtain ⟨h₁, e₁⟩ := jpart u₁ hu₁0 hu₁8
      obtain ⟨h₂, e₂⟩ := jpart u₂ hu₂0 hu₂8
      refine ⟨u₁, u₂, h₁, h₂, ?_⟩
      rw [e₁, e₂, hu₁, hu₂]
      have h15 : (62208 : k) ≠ 0 := by
        have := num_ne (k := k) hp2 hp3 8 5
        norm_num at this; exact this
      have h4ne : (4 : k) ≠ 0 := by
        rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
      intro h
      apply h15
      rw [show (2 : k) - 1 = 1 by ring, show ((-1 : k) - 1) ^ 2 = 4 by ring, one_pow, div_one,
        eq_div_iff h4ne] at h
      linear_combination -h
    · intro hp3 u
      subst hp3
      rw [hΔ]
      have h3 : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
      rw [show (-1769472 : k) = -589824 * 3 by norm_num, h3]
      ring
  · dsimp only
    have hΔW : ∀ u : k, (WeierstrassCurve.mk 0 0 0 (-(u ^ 3 - u) ^ 2) 0).Δ = 64 * (u ^ 3 - u) ^ 6 := by
      intro u
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    refine ⟨hΔW, ?_, ?_⟩
    · intro u hu
      have h64 : (64 : k) ≠ 0 := by
        rw [show (64 : k) = 2 ^ 6 by norm_num]; exact pow_ne_zero _ h2
      have hne : 64 * (u ^ 3 - u) ^ 6 ≠ 0 := mul_ne_zero h64 (pow_ne_zero _ hu)
      refine ⟨⟨by rw [hΔW]; exact isUnit_iff_ne_zero.mpr hne⟩, ?_, ?_⟩
      · rw [jform, hΔW, div_eq_iff hne]
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
        ring
      · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 3 - u) (n := 2) two_pos
        have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ; exact hu hμ.symm
        refine ⟨⟨(Units.mk0 μ hμ0)⁻¹, 0, 0, 0⟩, ?_⟩
        ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
          WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
          WeierstrassCurve.variableChange_a₆]
        rw [← hμ]; ring
    · obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
      have h1 : (p - 1) / 2 = 2 * m + 1 := by omega
      have h2' : p - 1 = (2 * m + 1) + (2 * m + 1) := by omega
      rw [h1, h2']
      have e : (X ^ 3 - X : k[X]) ^ (2 * m + 1) =
          X ^ (2 * m + 1) * expand k 2 ((X - 1) ^ (2 * m + 1)) := by
        rw [map_pow, map_sub, expand_X, map_one, ← mul_pow]; ring
      rw [e, coeff_X_pow_mul, coeff_expand two_pos]
      simp only [ite_eq_right_iff]
      intro h
      omega
  · intro a b Q
    dsimp only
    intro h₀
    have hΔ : ∀ u : k, (WeierstrassCurve.mk 0 0 0 (a * Q.eval u ^ 2) (b * Q.eval u ^ 3)).Δ =
        Q.eval u ^ 6 * (WeierstrassCurve.mk 0 0 0 a b).Δ := by
      intro u
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    refine ⟨hΔ, ?_, ?_⟩
    · intro u hu
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (Q.eval u) (n := 2) two_pos
      have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ; exact hu hμ.symm
      set C : WeierstrassCurve.VariableChange k := ⟨(Units.mk0 μ hμ0)⁻¹, 0, 0, 0⟩
      have hC : C • (WeierstrassCurve.mk 0 0 0 a b) =
          WeierstrassCurve.mk 0 0 0 (a * Q.eval u ^ 2) (b * Q.eval u ^ 3) := by
        ext <;> simp [C, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
          WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
          WeierstrassCurve.variableChange_a₆] <;> rw [← hμ] <;> ring
      have hE : (WeierstrassCurve.mk 0 0 0 (a * Q.eval u ^ 2) (b * Q.eval u ^ 3)).IsElliptic := by
        rw [← hC]; infer_instance
      refine ⟨hE, ?_, C, hC⟩
      rw [j_congr hE hC.symm, WeierstrassCurve.variableChange_j]
    · intro u x₁ v₁ v₂ h1 h2
      linear_combination (Q.eval u ^ 2 * v₁ ^ 2) * h2 + Q.eval u ^ 3 * h1
