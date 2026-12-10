import OMAStatements.S_mo_337751
import Mathlib

namespace OMA.Sol337751
open OMA.S_mo_337751 Matrix

theorem single_neg' {n : ℕ} (i j : Fin n) (a : ℤ) :
    Matrix.single i j (-a) = -Matrix.single i j a := by
  ext r s; simp only [Matrix.single_apply, Matrix.neg_apply]; split_ifs <;> simp

theorem elem_coe {n : ℕ} (p q : Fin n) (h : p ≠ q) (a : ℤ) :
    (elemSL p q h a).1 = 1 + Matrix.single p q a := rfl

theorem elem_mul {n : ℕ} (p q : Fin n) (h : p ≠ q) (a b : ℤ) :
    elemSL p q h a * elemSL p q h b = elemSL p q h (a + b) := by
  apply Subtype.ext
  show (1 + Matrix.single p q a) * (1 + Matrix.single p q b) = 1 + Matrix.single p q (a + b)
  rw [mul_add, add_mul, add_mul, Matrix.single_mul_single_of_ne (h := h.symm), Matrix.single_add]
  simp only [mul_one, one_mul, add_zero]
  abel

theorem elem_zero {n : ℕ} (p q : Fin n) (h : p ≠ q) : elemSL p q h 0 = 1 := by
  apply Subtype.ext
  show 1 + Matrix.single p q (0 : ℤ) = 1
  simp

theorem elem_inv {n : ℕ} (p q : Fin n) (h : p ≠ q) (a : ℤ) :
    (elemSL p q h a)⁻¹ = elemSL p q h (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [elem_mul, add_neg_cancel, elem_zero])

theorem commutator {n : ℕ} (z k l : Fin n) (hzk : z ≠ k) (hkl : k ≠ l) (hzl : z ≠ l) (m : ℤ) :
    elemSL z k hzk 1 * elemSL k l hkl m * (elemSL z k hzk 1)⁻¹ * (elemSL k l hkl m)⁻¹ =
      elemSL z l hzl m := by
  rw [elem_inv, elem_inv]
  apply Subtype.ext
  show (1 + Matrix.single z k 1) * (1 + Matrix.single k l m) * (1 + Matrix.single z k (-1)) *
      (1 + Matrix.single k l (-m)) = 1 + Matrix.single z l m
  simp [mul_add, add_mul, hzk, hkl, hzl, hzk.symm, hkl.symm, hzl.symm, single_neg']
  abel

theorem weyl_conj {n : ℕ} (z l : Fin n) (hzl : z ≠ l) (m : ℤ) :
    elemSL z l hzl 1 * elemSL l z hzl.symm (-1) * elemSL z l hzl 1 * elemSL z l hzl m *
      (elemSL z l hzl 1 * elemSL l z hzl.symm (-1) * elemSL z l hzl 1)⁻¹ =
      elemSL l z hzl.symm (-m) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  show (1 + Matrix.single z l 1) * (1 + Matrix.single l z (-1)) * (1 + Matrix.single z l 1) *
      (1 + Matrix.single z l m) = (1 + Matrix.single l z (-m)) * ((1 + Matrix.single z l 1) *
      (1 + Matrix.single l z (-1)) * (1 + Matrix.single z l 1))
  simp [mul_add, add_mul, hzl, hzl.symm, single_neg']
  abel

theorem weyl_mat {n : ℕ} (z l : Fin n) (hzl : z ≠ l) :
    (elemSL z l hzl 1 * elemSL l z hzl.symm (-1) * elemSL z l hzl 1).1 =
      1 + Matrix.single z l 1 - Matrix.single l z 1 - Matrix.single z z 1 - Matrix.single l l 1 := by
  show (1 + Matrix.single z l 1) * (1 + Matrix.single l z (-1)) * (1 + Matrix.single z l 1) = _
  simp [mul_add, add_mul, hzl, hzl.symm, single_neg']
  abel

theorem weyl_pow {n : ℕ} (z l : Fin n) (hzl : z ≠ l) :
    (elemSL z l hzl 1 * elemSL l z hzl.symm (-1) * elemSL z l hzl 1) ^ (4 : ℕ) = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, weyl_mat]
  have h2 : (1 + Matrix.single z l (1 : ℤ) - Matrix.single l z 1 - Matrix.single z z 1 -
      Matrix.single l l 1) ^ 2 = 1 + Matrix.single z z (-2) + Matrix.single l l (-2) := by
    rw [pow_two]
    simp [mul_add, add_mul, mul_sub, sub_mul, hzl, hzl.symm, single_neg']
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply,
      Matrix.neg_apply]
    split_ifs <;> simp_all <;> omega
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, pow_two]
  simp [mul_add, add_mul, hzl, hzl.symm, single_neg']
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply,
    Matrix.neg_apply]
  split_ifs <;> simp_all <;> omega

theorem elem_zpow {n : ℕ} (p q : Fin n) (h : p ≠ q) (a : ℤ) (k : ℤ) :
    (elemSL p q h a) ^ k = elemSL p q h (a * k) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, mul_zero, elem_zero]
  | succ k ih => rw [_root_.zpow_add_one, ih, elem_mul]; ring_nf
  | pred k ih => rw [_root_.zpow_sub_one, ih, elem_inv, elem_mul]; ring_nf

theorem elem_upper {n : ℕ} (p q : Fin n) (h : p ≠ q) (hpq : p < q) (a : ℤ) :
    IsUpperUni (elemSL p q h a) := by
  refine ⟨fun i => ?_, fun i j hji => ?_⟩
  · rw [elem_coe]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    rw [if_neg (fun h' => h (h'.1.trans h'.2.symm))]; simp
  · rw [elem_coe]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    rw [if_neg (fun h' => absurd h' (ne_of_gt hji)), if_neg]
    · simp
    · rintro ⟨rfl, rfl⟩; exact absurd (lt_trans hpq hji) (lt_irrefl _)

section
variable {n : ℕ} (hn : 2 ≤ n)

def z0 : Fin n := ⟨0, by omega⟩
def lN : Fin n := ⟨n - 1, by omega⟩

theorem zl_ne : z0 hn ≠ lN hn := by
  intro h; have := congrArg Fin.val h; simp [z0, lN] at this; omega

theorem zl_lt : z0 hn < lN hn := by
  rw [Fin.lt_def]; simp [z0, lN]; omega

theorem corner_eq (m : ℤ) : cornerSL hn m = elemSL (z0 hn) (lN hn) (zl_ne hn) m := rfl

theorem upper_l (B : SpecialLinearGroup (Fin n) ℤ) (hB : IsUpperUni B) (c : Fin n) :
    B.1 (lN hn) c = if c = lN hn then 1 else 0 := by
  split_ifs with h
  · rw [h]; exact hB.1 _
  · apply hB.2
    rw [Fin.lt_def]; have := c.isLt
    have : c.val ≠ n - 1 := fun e => h (Fin.ext (by simp [lN, e]))
    simp [lN]; omega

theorem upper_z (B : SpecialLinearGroup (Fin n) ℤ) (hB : IsUpperUni B) (r : Fin n) :
    B.1 r (z0 hn) = if r = z0 hn then 1 else 0 := by
  split_ifs with h
  · rw [h]; exact hB.1 _
  · apply hB.2
    rw [Fin.lt_def]
    have : r.val ≠ 0 := fun e => h (Fin.ext (by simp [z0, e]))
    simp [z0]; omega

theorem corner_comm (m : ℤ) (B : SpecialLinearGroup (Fin n) ℤ) (hB : IsUpperUni B) :
    cornerSL hn m * B = B * cornerSL hn m := by
  apply Subtype.ext
  show (1 + Matrix.single (z0 hn) (lN hn) m) * B.1 = B.1 * (1 + Matrix.single (z0 hn) (lN hn) m)
  rw [add_mul, mul_add, one_mul, mul_one]
  congr 1
  ext r c
  by_cases hr : r = z0 hn
  · subst hr
    rw [Matrix.single_mul_apply_same, upper_l hn B hB]
    by_cases hc : c = lN hn
    · subst hc; rw [Matrix.mul_single_apply_same, upper_z hn B hB]; simp
    · rw [Matrix.mul_single_apply_of_ne (hbj := hc)]; simp [hc]
  · rw [Matrix.single_mul_apply_of_ne (h := hr)]
    by_cases hc : c = lN hn
    · subst hc; rw [Matrix.mul_single_apply_same, upper_z hn B hB]; simp [hr]
    · rw [Matrix.mul_single_apply_of_ne (hbj := hc)]

theorem center_iff (A : SpecialLinearGroup (Fin n) ℤ) :
    InCenterU A ↔ ∃ m : ℤ, A = cornerSL hn m := by
  constructor
  · rintro ⟨hA, hcomm⟩
    have key : ∀ (i : Fin n) (hi : i.val + 1 < n),
        A.1 * Matrix.single i ⟨i.val + 1, hi⟩ 1 = Matrix.single i ⟨i.val + 1, hi⟩ 1 * A.1 := by
      intro i hi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congrArg Fin.val e; simp at this
      have hlt : i < ⟨i.val + 1, hi⟩ := by rw [Fin.lt_def]; simp
      have := congrArg Subtype.val (hcomm _ (elem_upper i ⟨i.val + 1, hi⟩ hne hlt 1))
      change A.1 * (1 + Matrix.single i ⟨i.val + 1, hi⟩ 1) =
        (1 + Matrix.single i ⟨i.val + 1, hi⟩ 1) * A.1 at this
      rw [mul_add, add_mul, mul_one, one_mul] at this
      exact add_left_cancel this
    have col : ∀ (i : Fin n), i.val + 1 < n → ∀ r, r ≠ i → A.1 r i = 0 := by
      intro i hi r hr
      have := congrFun (congrFun (key i hi) r) ⟨i.val + 1, hi⟩
      rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne (h := hr)] at this
      simpa using this
    have row : ∀ (i : Fin n) (hi : i.val + 1 < n) c, c ≠ ⟨i.val + 1, hi⟩ →
        A.1 ⟨i.val + 1, hi⟩ c = 0 := by
      intro i hi c hc
      have := congrFun (congrFun (key i hi) i) c
      rw [Matrix.mul_single_apply_of_ne (hbj := hc), Matrix.single_mul_apply_same] at this
      simpa using this.symm
    refine ⟨A.1 (z0 hn) (lN hn), Subtype.ext ?_⟩
    show A.1 = 1 + Matrix.single (z0 hn) (lN hn) (A.1 (z0 hn) (lN hn))
    ext r c
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [hA.1 r, if_pos rfl, if_neg (fun h => zl_ne hn (h.1.trans h.2.symm))]; simp
    · rw [if_neg hrc]
      by_cases hzl : z0 hn = r ∧ lN hn = c
      · rw [if_pos hzl, ← hzl.1, ← hzl.2]; simp
      · rw [if_neg hzl, add_zero]
        by_cases hcl : c.val + 1 < n
        · exact col c hcl r hrc
        · have hc : c = lN hn := Fin.ext (by simp [lN]; omega)
          have hrz : r.val ≠ 0 := fun e => hzl ⟨Fin.ext (by simp [z0, e]), hc.symm⟩
          have := row ⟨r.val - 1, by omega⟩ (by simp; omega) c (by
            intro e; apply hrc; rw [e]; ext; simp; omega)
          rwa [show (⟨(⟨r.val - 1, by omega⟩ : Fin n).val + 1, by simp; omega⟩ : Fin n) = r by
            ext; simp; omega] at this
  · rintro ⟨m, rfl⟩
    exact ⟨elem_upper _ _ _ (zl_lt hn) m, fun B hB => corner_comm hn m B hB⟩

theorem upper_mul_corner (U : SpecialLinearGroup (Fin n) ℤ) (hU : IsUpperUni U) (m : ℤ) :
    IsUpperUni (U * cornerSL hn m) := by
  have e : ∀ r c, (U * cornerSL hn m).1 r c = U.1 r c + (U.1 * Matrix.single (z0 hn) (lN hn) m) r c := by
    intro r c
    show (U.1 * (1 + Matrix.single (z0 hn) (lN hn) m)) r c = _
    rw [mul_add, mul_one, Matrix.add_apply]
  refine ⟨fun i => ?_, fun i j hji => ?_⟩
  · rw [e, hU.1]
    by_cases hi : i = lN hn
    · subst hi
      rw [Matrix.mul_single_apply_same, hU.2 _ _ (zl_lt hn)]; simp
    · rw [Matrix.mul_single_apply_of_ne (hbj := hi)]; simp
  · rw [e, hU.2 _ _ hji]
    have hj : j ≠ lN hn := by
      intro h; subst h; rw [Fin.lt_def] at hji; have := i.isLt; simp [lN] at hji; omega
    rw [Matrix.mul_single_apply_of_ne (hbj := hj)]; simp

end

end OMA.Sol337751

open OMA.Sol337751 in
/-- Commuting with the elementary e_{i,i+1}(1) kills every off-corner entry, so Z(U) is the
corner subgroup e_{1,n}(Z) ≅ Z; the commutator, Weyl-element and Bruhat statements follow by
expanding products of elementary matrices with E_{ij}E_{kl} = δ_{jk}E_{il}. -/
theorem OMA.solution : type_of% @OMA.S_mo_337751.main := by
  refine ⟨fun n hn A => center_iff hn A, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hent : ∀ a : ℤ, (OMA.S_mo_337751.cornerSL hn a).1 (z0 hn) (lN hn) = a := by
      intro a
      rw [corner_eq, elem_coe]
      simp [Matrix.one_apply_ne (zl_ne hn)]
    have inj : Function.Injective (OMA.S_mo_337751.cornerSL hn) := by
      intro a b h
      have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin n) ℤ => A.1 (z0 hn) (lN hn)) h
      simpa [hent] using this
    refine ⟨elem_zero _ _ _, fun m k => elem_mul _ _ _ m k, inj, fun A => ⟨?_, ?_⟩⟩
    · rintro ⟨hA, hgen⟩
      obtain ⟨a, rfl⟩ := (center_iff hn A).1 hA
      obtain ⟨k, hk⟩ := hgen (OMA.S_mo_337751.cornerSL hn 1) ((center_iff hn _).2 ⟨1, rfl⟩)
      rw [corner_eq, corner_eq, elem_zpow, ← corner_eq] at hk
      have h1 : a * k = 1 := (inj hk).symm
      rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
      · left; rw [h]
      · right; rw [h]
    · rintro (rfl | rfl)
      · refine ⟨(center_iff hn _).2 ⟨1, rfl⟩, fun B hB => ?_⟩
        obtain ⟨b, rfl⟩ := (center_iff hn B).1 hB
        refine ⟨b, ?_⟩
        rw [corner_eq, corner_eq, elem_zpow, one_mul]
      · refine ⟨(center_iff hn _).2 ⟨-1, rfl⟩, fun B hB => ?_⟩
        obtain ⟨b, rfl⟩ := (center_iff hn B).1 hB
        refine ⟨-b, ?_⟩
        rw [corner_eq, corner_eq, elem_zpow, neg_one_mul, neg_neg]
  · intro n hn k hk0 hkn m e1k ekn
    exact commutator _ _ _ _ _ _ m
  · intro n hn
    exact ⟨fun m => weyl_conj (z0 hn) (lN hn) (zl_ne hn) m, weyl_pow (z0 hn) (lN hn) (zl_ne hn)⟩
  · rintro n hn g m ⟨L, D, U, hL, hD, hU, rfl⟩
    exact ⟨L, D, U * OMA.S_mo_337751.cornerSL hn m, hL, hD, upper_mul_corner hn U hU m,
      by simp only [mul_assoc]⟩
  · intro n hn i j
    constructor
    · rintro ⟨hij, hj, hi⟩
      constructor
      · ext; simp only
        by_contra h
        exact hi ⟨0, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
      · ext; simp only
        by_contra h
        have := j.isLt
        exact hj ⟨n - 1, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    · rintro ⟨rfl, rfl⟩
      refine ⟨by rw [Fin.lt_def]; simp; omega, fun k hk => ?_, fun k hk => ?_⟩
      · rw [Fin.lt_def] at hk; have := k.isLt; simp at hk; omega
      · rw [Fin.lt_def] at hk; simp at hk
