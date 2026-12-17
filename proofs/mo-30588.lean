import OMAStatements.S_mo_30588
import Mathlib

namespace OMA.P_mo_30588
open OMA.S_mo_30588

theorem sumFin_eq : ∀ {g : Nat} (f : Fin g → Int), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n+1, f => by rw [sumFin, sumFin_eq, Fin.sum_univ_succ]; rfl

theorem om_add_left (g : Nat) (u v w : Vec2 g) :
    sympForm g (u + v) w = sympForm g u w + sympForm g v w := by
  simp only [sympForm, sumFin_eq]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp; ring

theorem om_smul_left (g : Nat) (a : ℤ) (u w : Vec2 g) :
    sympForm g (a • u) w = a * sympForm g u w := by
  simp only [sympForm, sumFin_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp; ring

theorem om_anti (g : Nat) (u v : Vec2 g) : sympForm g u v = - sympForm g v u := by
  simp only [sympForm, sumFin_eq]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem om_self (g : Nat) (c : Vec2 g) : sympForm g c c = 0 := by
  have := om_anti g c c; omega

theorem om_add_right (g : Nat) (u v w : Vec2 g) :
    sympForm g w (u + v) = sympForm g w u + sympForm g w v := by
  rw [om_anti, om_add_left, om_anti g u, om_anti g v]; ring

theorem om_smul_right (g : Nat) (a : ℤ) (u w : Vec2 g) :
    sympForm g w (a • u) = a * sympForm g w u := by
  rw [om_anti, om_smul_left, om_anti g u]; ring

theorem T_eq (g : Nat) (c v : Vec2 g) : dehnTwist g c v = v + sympForm g v c • c := by
  funext i; ext <;> simp [dehnTwist]

theorem Tinv_eq (g : Nat) (c v : Vec2 g) : dehnTwistInv g c v = v - sympForm g v c • c := by
  funext i; ext <;> simp [dehnTwistInv]

theorem T_om (g : Nat) (c u v : Vec2 g) :
    sympForm g (dehnTwist g c u) (dehnTwist g c v) = sympForm g u v := by
  rw [T_eq, T_eq]
  simp only [om_add_left, om_add_right, om_smul_left, om_smul_right, om_self]
  rw [om_anti g c v]; ring

theorem part1 (g : Nat) (c u v : Vec2 g) :
      sympForm g (dehnTwist g c u) (dehnTwist g c v) = sympForm g u v ∧
      dehnTwistInv g c (dehnTwist g c v) = v ∧
      dehnTwist g c (dehnTwistInv g c v) = v := by
  refine ⟨T_om g c u v, ?_, ?_⟩
  · rw [T_eq, Tinv_eq]; simp only [om_add_left, om_smul_left, om_self]; module
  · rw [T_eq, Tinv_eq]
    simp only [sub_eq_add_neg, om_add_left, ← neg_smul, om_smul_left, om_self]; module

theorem part1b (g : Nat) (c₁ c₂ v : Vec2 g) :
      (sympForm g c₁ c₂ = 0 →
        dehnTwist g c₁ (dehnTwist g c₂ v) = dehnTwist g c₂ (dehnTwist g c₁ v)) ∧
      (sympForm g c₁ c₂ * sympForm g c₁ c₂ = 1 →
        dehnTwist g c₁ (dehnTwist g c₂ (dehnTwist g c₁ v)) =
        dehnTwist g c₂ (dehnTwist g c₁ (dehnTwist g c₂ v))) := by
  constructor
  · intro h
    simp only [T_eq, om_add_left, om_smul_left]
    rw [om_anti g c₂ c₁, h]; module
  · intro h
    simp only [T_eq, om_add_left, om_smul_left, om_self]
    rw [om_anti g c₂ c₁]
    linear_combination (norm := module)
      h • ((-sympForm g v c₁) • c₁ + (sympForm g v c₂) • c₂)

theorem applyWord_om (g : Nat) (w : List (Vec2 g)) (u v : Vec2 g) :
    sympForm g (applyWord g w u) (applyWord g w v) = sympForm g u v := by
  induction w with
  | nil => rfl
  | cons c rest ih => simp only [applyWord, T_om, ih]

theorem T_lin (g : Nat) (c : Vec2 g) : IsLinearMap ℤ (dehnTwist g c) := by
  constructor
  · intro u v; simp only [T_eq, om_add_left]; module
  · intro a u; simp only [T_eq, om_smul_left]; module

theorem applyWord_lin (g : Nat) (w : List (Vec2 g)) : IsLinearMap ℤ (applyWord g w) := by
  induction w with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons c rest ih =>
    constructor
    · intro u v; simp only [applyWord, ih.map_add, (T_lin g c).map_add]
    · intro a u; simp only [applyWord, ih.map_smul, (T_lin g c).map_smul]

theorem iterWord_lin (g : Nat) (w : List (Vec2 g)) (k : Nat) :
    IsLinearMap ℤ (iterWord g w k) := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    constructor
    · intro u v; simp only [iterWord, ih.map_add, (applyWord_lin g w).map_add]
    · intro a u; simp only [iterWord, ih.map_smul, (applyWord_lin g w).map_smul]

theorem vecNeg_eq (g : Nat) (v : Vec2 g) : vecNeg v = -v := rfl

theorem neg_lin (g : Nat) : IsLinearMap ℤ (fun v : Vec2 g => vecNeg v) := by
  constructor
  · intro u v; simp only [vecNeg_eq]; abel
  · intro a u; simp only [vecNeg_eq, smul_neg]

theorem id_lin (g : Nat) : IsLinearMap ℤ (fun v : Vec2 g => v) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def e1 : Vec2 1 := fun _ => (1, 0)
def f1 : Vec2 1 := fun _ => (0, 1)

theorem decomp1 (v : Vec2 1) : v = (v 0).1 • e1 + (v 0).2 • f1 := by
  funext i; fin_cases i; ext <;> simp [e1, f1]

theorem ext1 (L M : Vec2 1 → Vec2 1) (hL : IsLinearMap ℤ L) (hM : IsLinearMap ℤ M)
    (he : L e1 = M e1) (hf : L f1 = M f1) : ∀ v, L v = M v := by
  intro v; rw [decomp1 v, hL.map_add, hM.map_add, hL.map_smul, hL.map_smul, hM.map_smul,
    hM.map_smul, he, hf]

def b1 : Vec2 2 := fun i => if i.val = 0 then (1, 0) else (0, 0)
def b2 : Vec2 2 := fun i => if i.val = 0 then (0, 1) else (0, 0)
def b3 : Vec2 2 := fun i => if i.val = 0 then (0, 0) else (1, 0)
def b4 : Vec2 2 := fun i => if i.val = 0 then (0, 0) else (0, 1)

theorem decomp2 (v : Vec2 2) : v = (v 0).1 • b1 + (v 0).2 • b2 + (v 1).1 • b3 + (v 1).2 • b4 := by
  funext i; fin_cases i <;> ext <;> simp [b1, b2, b3, b4]

theorem ext2 (L M : Vec2 2 → Vec2 2) (hL : IsLinearMap ℤ L) (hM : IsLinearMap ℤ M)
    (h1 : L b1 = M b1) (h2 : L b2 = M b2) (h3 : L b3 = M b3) (h4 : L b4 = M b4) :
    ∀ v, L v = M v := by
  intro v; rw [decomp2 v]
  simp only [hL.map_add, hM.map_add, hL.map_smul, hM.map_smul, h1, h2, h3, h4]

theorem order1 (w : List (Vec2 1)) (d : Nat) (hd : 0 < d)
    (he : iterWord 1 w d e1 = e1) (hf : iterWord 1 w d f1 = f1)
    (hk : ∀ k, 0 < k → k < d → ¬ (iterWord 1 w k e1 = e1 ∧ iterWord 1 w k f1 = f1)) :
    HasExactWordOrder 1 w d :=
  ⟨hd, ext1 _ _ (iterWord_lin 1 w d) (id_lin 1) he hf,
    fun k h0 hkd h => hk k h0 hkd ⟨h e1, h f1⟩⟩

theorem order2 (w : List (Vec2 2)) (d : Nat) (hd : 0 < d)
    (h1 : iterWord 2 w d b1 = b1) (h2 : iterWord 2 w d b2 = b2)
    (h3 : iterWord 2 w d b3 = b3) (h4 : iterWord 2 w d b4 = b4)
    (hk : ∀ k, 0 < k → k < d → ¬ (iterWord 2 w k b1 = b1 ∧ iterWord 2 w k b2 = b2 ∧
      iterWord 2 w k b3 = b3 ∧ iterWord 2 w k b4 = b4)) :
    HasExactWordOrder 2 w d :=
  ⟨hd, ext2 _ _ (iterWord_lin 2 w d) (id_lin 2) h1 h2 h3 h4,
    fun k h0 hkd h => hk k h0 hkd ⟨h b1, h b2, h b3, h b4⟩⟩

end OMA.P_mo_30588

open OMA.P_mo_30588 OMA.S_mo_30588 in
/-- Dehn twists are symplectic transvections v ↦ v + ω(v,c)c (bilinear algebra for the general
laws); concrete orders follow by linearity from kernel computation on a basis. -/
theorem OMA.solution : type_of% @OMA.S_mo_30588.main := by
  refine ⟨fun g c u v => part1 g c u v, fun g c₁ c₂ v => part1b g c₁ c₂ v,
    fun g w u v => applyWord_om g w u v, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | decide +kernel
    | (apply order1 <;> first | decide +kernel | (intro k h0 hk; interval_cases k <;> decide +kernel))
    | (apply order2 <;> first | decide +kernel | (intro k h0 hk; interval_cases k <;> decide +kernel))
    | (exact ext1 _ _ (iterWord_lin _ _ _) (neg_lin 1) (by decide +kernel) (by decide +kernel))
    | (exact ext2 _ _ (iterWord_lin _ _ _) (neg_lin 2) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
    | (exact ext2 _ _ (applyWord_lin _ _) (neg_lin 2) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
