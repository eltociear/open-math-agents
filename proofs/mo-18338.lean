import OMAStatements.S_mo_18338
import Mathlib

namespace OMA.P_mo_18338
open OMA.S_mo_18338

instance instSR (S : OMA.S_mo_18338.Semiring) : _root_.Semiring S.Carrier where
  add := S.str.add
  zero := S.str.zero
  mul := S.str.mul
  one := S.str.one
  add_assoc := S.str.add_assoc
  zero_add := S.str.zero_add
  add_zero := fun a => (S.str.add_comm a _).trans (S.str.zero_add a)
  add_comm := S.str.add_comm
  mul_assoc := S.str.mul_assoc
  one_mul := S.str.one_mul
  mul_one := S.str.mul_one
  zero_mul := S.str.zero_mul
  mul_zero := S.str.mul_zero
  left_distrib := S.str.left_distrib
  right_distrib := S.str.right_distrib
  nsmul := fun k a => OMA.S_mo_18338.nsmul S k a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl

instance instGrp (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

instance instDec (G : FinGrp) : DecidableEq G.Carrier := G.decEq

instance instFT (G : FinGrp) : Fintype G.Carrier :=
  ⟨⟨(G.elems : Multiset G.Carrier), Multiset.coe_nodup.2 G.nodup_elems⟩,
    fun x => Multiset.mem_coe.2 (G.mem_elems x)⟩

lemma listSum_eq (S : OMA.S_mo_18338.Semiring) (l : List S.Carrier) : listSum S l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [listSum, ih, List.sum_cons]; rfl

lemma conv_eq (G : FinGrp) (S : OMA.S_mo_18338.Semiring) (f h : G.Carrier → S.Carrier)
    (x : G.Carrier) : finConv G S f h x = ∑ y, f y * h (y⁻¹ * x) := by
  unfold finConv
  rw [listSum_eq, Finset.sum_eq_multiset_sum]
  show _ = (Multiset.map _ (G.elems : Multiset G.Carrier)).sum
  rw [Multiset.map_coe, Multiset.sum_coe]
  rfl

lemma delta_eq (G : FinGrp) (S : OMA.S_mo_18338.Semiring) (x : G.Carrier) :
    finDelta G S x = if x = 1 then 1 else 0 := by
  unfold finDelta
  split
  · next hp _ => exact (if_pos hp).symm
  · next hp _ => exact (if_neg hp).symm

def tropSR : SemiringOn (Option Int) where
  zero := none
  add := tropAdd
  one := some 0
  mul := tropMul
  add_assoc := by
    intro a b c; cases a <;> cases b <;> cases c <;> simp [tropAdd, max_assoc]
  add_comm := by
    intro a b; cases a <;> cases b <;> simp [tropAdd, max_comm]
  zero_add := by intro a; cases a <;> simp [tropAdd]
  mul_assoc := by
    intro a b c; cases a <;> cases b <;> cases c <;> simp [tropMul, add_assoc]
  one_mul := by intro a; cases a <;> simp [tropMul]
  mul_one := by intro a; cases a <;> simp [tropMul]
  zero_mul := by intro a; cases a <;> simp [tropMul]
  mul_zero := by intro a; cases a <;> simp [tropMul]
  left_distrib := by
    intro a b c; cases a <;> cases b <;> cases c <;> simp [tropAdd, tropMul] <;> omega
  right_distrib := by
    intro a b c; cases a <;> cases b <;> cases c <;> simp [tropAdd, tropMul] <;> omega

lemma le_add (a a' b b' : Option Int) (ha : tropLe a a') (hb : tropLe b b') :
    tropLe (tropAdd a b) (tropAdd a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [tropLe, tropAdd] <;> omega

lemma le_mul (a a' b b' : Option Int) (ha : tropLe a a') (hb : tropLe b b') :
    tropLe (tropMul a b) (tropMul a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [tropLe, tropMul] <;> omega

lemma le_list {α : Type} (l : List α) (F F' : α → Option Int) (h : ∀ y, tropLe (F y) (F' y)) :
    tropLe (listSum ⟨Option Int, tropSR⟩ (l.map F)) (listSum ⟨Option Int, tropSR⟩ (l.map F')) := by
  induction l with
  | nil => simp [listSum, tropLe, tropSR]
  | cons a l ih => exact le_add _ _ _ _ (h a) ih

lemma haar (G : Grp) (S : OMA.S_mo_18338.Semiring) (μ : LeftInvMeasure G S) (n : Nat)
    (htors : ∀ s : S.Carrier, nsmul S n s = S.str.zero)
    (A B : G.Carrier → Prop) (g : Fin n → G.Carrier)
    (hdis : ∀ i j : Fin n, i ≠ j → ∀ x, ¬ (B (G.mul (G.inv (g i)) x) ∧ B (G.mul (G.inv (g j)) x)))
    (hA : ∀ x, A x ↔ ∃ i : Fin n, B (G.mul (G.inv (g i)) x)) :
    μ.meas A = S.str.zero := by
  have key : ∀ k, k ≤ n →
      μ.meas (fun x => ∃ i : Fin n, i.val < k ∧ B (G.mul (G.inv (g i)) x)) = nsmul S k (μ.meas B) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (fun x => ∃ i : Fin n, i.val < 0 ∧ B (G.mul (G.inv (g i)) x)) = fun _ => False := by
        funext x; simp
      rw [this, μ.meas_empty]; rfl
    | succ k ih =>
      intro hk
      have e : (fun x => ∃ i : Fin n, i.val < k + 1 ∧ B (G.mul (G.inv (g i)) x)) =
          fun x => (∃ i : Fin n, i.val < k ∧ B (G.mul (G.inv (g i)) x)) ∨
            B (G.mul (G.inv (g ⟨k, by omega⟩)) x) := by
        funext x
        apply propext
        constructor
        · rintro ⟨i, hi, hb⟩
          by_cases h : i.val < k
          · exact Or.inl ⟨i, h, hb⟩
          · right
            have : i = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
            rw [← this]; exact hb
        · rintro (⟨i, hi, hb⟩ | hb)
          · exact ⟨i, by omega, hb⟩
          · exact ⟨⟨k, by omega⟩, by simp, hb⟩
      rw [e, μ.meas_union_disj, ih (by omega), μ.meas_left_inv]
      · rfl
      · rintro x ⟨⟨i, hi, hb⟩, hb'⟩
        exact hdis i ⟨k, by omega⟩ (fun h => by rw [h] at hi; simp at hi) x ⟨hb, hb'⟩
  have e : A = fun x => ∃ i : Fin n, i.val < n ∧ B (G.mul (G.inv (g i)) x) := by
    funext x; apply propext; rw [hA x]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  rw [e, key n le_rfl, htors]

lemma zmod_nsmul (n k : Nat) (s : (zmodSemiring n).Carrier) :
    (nsmul (zmodSemiring n) k s).val = (k * s.val) % (n + 1) := by
  induction k with
  | zero => simp [nsmul, zmodSemiring, zmodSemiringOn]
  | succ k ih =>
    simp only [nsmul]
    show ((nsmul (zmodSemiring n) k s).val + s.val) % (n + 1) = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

end OMA.P_mo_18338

open OMA.S_mo_18338 OMA.P_mo_18338 in
/-- Convolution semiring via Mathlib sums and group reindexing; Haar obstruction by additivity over
n disjoint translates; idempotency from two disjoint points; Boolean convolution by direct
manipulation; tropical semiring by case analysis with monotone list sums. -/
theorem OMA.solution : type_of% @OMA.S_mo_18338.main := by
  refine ⟨?_, ⟨haar, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G S
    have hz : ∀ (u : S.Carrier), S.str.add u = (u + ·) := fun _ => rfl
    refine ⟨{ zero := fun _ => S.str.zero
              add := fun f h x => S.str.add (f x) (h x)
              one := finDelta G S
              mul := finConv G S
              add_assoc := fun a b c => funext fun x => S.str.add_assoc _ _ _
              add_comm := fun a b => funext fun x => S.str.add_comm _ _
              zero_add := fun a => funext fun x => S.str.zero_add _
              mul_assoc := ?_
              one_mul := ?_
              mul_one := ?_
              zero_mul := ?_
              mul_zero := ?_
              left_distrib := ?_
              right_distrib := ?_ }, rfl, rfl, rfl, rfl⟩
    · intro a b c
      funext x
      simp only [conv_eq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft z)]
      apply Finset.sum_congr rfl
      intro w _
      simp [mul_inv_rev, mul_assoc]
    · intro a
      funext x
      simp [conv_eq, delta_eq]
    · intro a
      funext x
      simp [conv_eq, delta_eq, inv_mul_eq_one]
    · intro a
      funext x
      show finConv G S (fun _ => (0 : S.Carrier)) a x = 0
      simp [conv_eq]
    · intro a
      funext x
      show finConv G S a (fun _ => (0 : S.Carrier)) x = 0
      simp [conv_eq]
    · intro a b c
      funext x
      show finConv G S a (fun y => b y + c y) x = finConv G S a b x + finConv G S a c x
      simp [conv_eq, mul_add, Finset.sum_add_distrib]
    · intro a b c
      funext x
      show finConv G S (fun y => a y + b y) c x = finConv G S a c x + finConv G S b c x
      simp [conv_eq, add_mul, Finset.sum_add_distrib]
  · intro n μ
    apply haar intAddGrp (zmodSemiring n) μ (n + 1) ?_ _ (fun (x : Int) => x % ((n : Int) + 1) = 0)
      (fun i => (i.val : Int))
    · rintro i j hij (x : Int) ⟨h1, h2⟩
      apply hij
      change (-(i.val : Int) + x) % ((n : Int) + 1) = 0 at h1
      change (-(j.val : Int) + x) % ((n : Int) + 1) = 0 at h2
      have hm : (0 : Int) < (n : Int) + 1 := by omega
      have a1 : x % ((n : Int) + 1) = (i.val : Int) % ((n : Int) + 1) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (by
          rw [show x - (i.val : Int) = -(i.val : Int) + x by ring]; exact h1)
      have a2 : x % ((n : Int) + 1) = (j.val : Int) % ((n : Int) + 1) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (by
          rw [show x - (j.val : Int) = -(j.val : Int) + x by ring]; exact h2)
      rw [Int.emod_eq_of_lt (a := (i.val : Int)) (by omega) (by omega)] at a1
      rw [Int.emod_eq_of_lt (a := (j.val : Int)) (by omega) (by omega)] at a2
      apply Fin.ext
      omega
    · rintro (x : Int)
      simp only [true_iff]
      have hm : (0 : Int) < (n : Int) + 1 := by omega
      refine ⟨⟨(x % ((n : Int) + 1)).toNat, by
        have := Int.emod_lt_of_pos x hm; have := Int.emod_nonneg x hm.ne'; omega⟩, ?_⟩
      change (-(((x % ((n : Int) + 1)).toNat : Nat) : Int) + x) % ((n : Int) + 1) = 0
      rw [Int.toNat_of_nonneg (Int.emod_nonneg x hm.ne')]
      have ed := Int.emod_def x ((n : Int) + 1)
      rw [show -(x % ((n : Int) + 1)) + x = ((n : Int) + 1) * (x / ((n : Int) + 1)) by
        rw [ed]; ring]
      exact Int.mul_emod_right _ _
    · intro s
      apply Fin.ext
      rw [zmod_nsmul]
      simp [zmodSemiring, zmodSemiringOn, Nat.mul_mod_right]
  · rintro G S g1 g2 hne ⟨μ, hμ⟩
    have h := μ.meas_union_disj (fun x => x = g1) (fun x => x = g2)
      (fun x ⟨h1, h2⟩ => hne (h1.symm.trans h2))
    rw [hμ (fun x => x = g1 ∨ x = g2) ⟨g1, Or.inl rfl⟩, hμ (fun x => x = g1) ⟨g1, rfl⟩,
      hμ (fun x => x = g2) ⟨g2, rfl⟩] at h
    refine ⟨h.symm, fun s => ?_⟩
    calc S.str.add s s = S.str.add (S.str.mul s S.str.one) (S.str.mul s S.str.one) := by
          rw [S.str.mul_one]
      _ = S.str.mul s (S.str.add S.str.one S.str.one) := (S.str.left_distrib _ _ _).symm
      _ = s := by rw [← h, S.str.mul_one]
  · intro G S h
    refine ⟨fun l => match l with
      | [] => S.str.zero
      | _ :: _ => S.str.one, rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro A B
      cases A with
      | nil => exact (S.str.zero_add _).symm
      | cons x A =>
        cases B with
        | nil => exact ((S.str.add_comm _ _).trans (S.str.zero_add _)).symm
        | cons y B => exact h.symm
    · intro g A
      cases A <;> rfl
  · intro G X Y Z
    have hm : ∀ a b : G.Carrier, G.mul a b = a * b := fun _ _ => rfl
    have hi : ∀ a : G.Carrier, G.inv a = a⁻¹ := fun _ => rfl
    have h1 : G.one = (1 : G.Carrier) := rfl
    simp only [boolConv, minkowskiProd, hm, hi, h1]
    refine ⟨fun z => ⟨fun ⟨y, hx, hy⟩ => ⟨y, y⁻¹ * z, hx, hy, by group⟩,
        fun ⟨a, b, ha, hb, hab⟩ => ⟨a, ha, by rw [← hab]; group; exact hb⟩⟩,
      fun z => ⟨fun ⟨y, ⟨w, hw, hy⟩, hz⟩ => ⟨w, hw, w⁻¹ * y, hy, by group; group at hz; exact hz⟩,
        fun ⟨w, hw, v, hv, hz⟩ => ⟨w * v, ⟨w, hw, by group; exact hv⟩, by group; group at hz; exact hz⟩⟩,
      fun z => ⟨fun ⟨y, hy, hx⟩ => by subst hy; simpa using hx, fun hx => ⟨1, rfl, by simpa using hx⟩⟩,
      fun z => ⟨fun ⟨y, hx, hy⟩ => by rw [inv_mul_eq_one] at hy; subst hy; exact hx,
        fun hx => ⟨z, hx, by group⟩⟩,
      fun z => ⟨fun ⟨_, h, _⟩ => h, fun h => h.elim⟩,
      fun I F z => ⟨fun ⟨y, hx, i, hi⟩ => ⟨i, y, hx, hi⟩, fun ⟨i, y, hx, hi⟩ => ⟨y, hx, i, hi⟩⟩⟩
  · refine ⟨tropSR, rfl, rfl, rfl, rfl, by simp [tropSR, tropAdd], ?_⟩
    intro G f1 f2 h1 h2 hf hh x
    exact le_list _ _ _ (fun y => le_mul _ _ _ _ (hf y) (hh _))
