import OMAStatements.S_mo_360559
import Mathlib

namespace OMA.P_mo_360559
open OMA.S_mo_360559

def k (u : F5ˣ) : ℕ :=
  match (u : ZMod 5).val with
  | 2 => 1
  | 4 => 2
  | 3 => 3
  | _ => 0

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

noncomputable def iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

lemma iu4 : iu ^ 4 = 1 := by
  ext; simp [iu, Complex.I_pow_four]

lemma kmul : ∀ a b : F5ˣ, k (a * b) % 4 = (k a + k b) % 4 := by decide

lemma kone : k 1 = 0 := by decide

noncomputable def Lam : F5ˣ →* ℂˣ where
  toFun u := iu ^ k u
  map_one' := by
    show iu ^ k 1 = 1
    rw [kone, pow_zero]
  map_mul' a b := by
    show iu ^ k (a * b) = iu ^ k a * iu ^ k b
    rw [← pow_add, pow_eq_pow_mod (k (a * b)) iu4, pow_eq_pow_mod (k a + k b) iu4, kmul]

noncomputable def phi (c : F5) : ℂ :=
  if h : c = 0 then 0 else ((Lam (Units.mk0 c h))⁻¹ : ℂˣ)

lemma phi_mul (u : F5ˣ) (c : F5) : phi ((u : F5) * c) = ((Lam u)⁻¹ : ℂˣ) * phi c := by
  by_cases h : c = 0
  · simp [phi, h]
  · have h2 : (u : F5) * c ≠ 0 := mul_ne_zero u.ne_zero h
    have h3 : Units.mk0 ((u : F5) * c) h2 = u * Units.mk0 c h := Units.ext rfl
    simp only [phi, dif_neg h, dif_neg h2, h3, map_mul, mul_inv, Units.val_mul]

noncomputable def f (g : SL2F5) : ℂ := phi (g.1 1 0)

lemma e1 (t : F5ˣ) (x : F5) (g : SL2F5) :
    (borelElem t x * g).1 1 0 = ((t⁻¹ : F5ˣ) : F5) * g.1 1 0 := by
  show ((borelElem t x).1 * g.1) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  show (0 : F5) * g.1 0 0 + ((t⁻¹ : F5ˣ) : F5) * g.1 1 0 = _
  rw [zero_mul, zero_add]

lemma e2 (t : F5ˣ) (x : F5) (g : SL2F5) :
    (g * borelElem t x).1 1 0 = (t : F5) * g.1 1 0 := by
  show (g.1 * (borelElem t x).1) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  show g.1 1 0 * (t : F5) + g.1 1 1 * (0 : F5) = _
  rw [mul_zero, add_zero, mul_comm]

def w : SL2F5 := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

def u2 : F5ˣ := Units.mk0 2 (by decide)

lemma k2 : k u2 = 1 := by decide

end OMA.P_mo_360559

open OMA.S_mo_360559 OMA.P_mo_360559 in
/-- Disproof: with Λ the order-4 character of the units of F5 and f(g) = Λ(c)⁻¹ on the big cell (c the lower-left entry, f = 0 when c = 0), f lies in the restriction and the torus acts on it by Λ⁻¹, which differs from Λ. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360559.main) := by
  intro h
  have hInd : InParabolicInd Lam f := by
    intro t x g
    show phi _ = _ * phi _
    rw [e1, phi_mul, map_inv, inv_inv]
  have hU : ∀ (x : F5) (g : SL2F5), f (g * unipElem x) = f g := by
    intro x g
    show phi _ = phi _
    rw [show unipElem x = borelElem 1 x from rfl, e2]
    simp
  have hne : ∃ g : SL2F5, f g ≠ 0 := by
    refine ⟨w, ?_⟩
    show phi _ ≠ 0
    have hw : w.1 1 0 = 1 := by simp [w]
    rw [hw]
    unfold phi
    rw [dif_neg one_ne_zero]
    exact Units.ne_zero _
  have hT : ∀ (t : F5ˣ) (g : SL2F5), f (g * torusElem t) = ((Lam⁻¹ : F5ˣ →* ℂˣ) t : ℂ) * f g := by
    intro t g
    show phi _ = _ * phi _
    rw [show torusElem t = borelElem t 0 from rfl, e2, phi_mul]
    rfl
  have h1 := h Lam Lam⁻¹ f ⟨hInd, hU⟩ hne hT
  have h2 : (Lam u2)⁻¹ = Lam u2 := by
    have h3 := congrArg (fun χ : F5ˣ →* ℂˣ => χ u2) h1
    simpa using h3
  have h3 : Lam u2 = iu := by
    show iu ^ k u2 = iu
    rw [k2, pow_one]
  rw [h3] at h2
  have h4 : iu * iu = 1 := by
    nth_rewrite 1 [← h2]
    exact inv_mul_cancel iu
  have h5 := congrArg Units.val h4
  norm_num [iu] at h5
