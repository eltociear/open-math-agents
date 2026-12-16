import OMAStatements.S_mo_242174
import Mathlib

namespace OMA.P_mo_242174
open OMA.S_mo_242174 CategoryTheory

def edgeSign : Fin 5 → Signs :=
  ![(true, false, true, false), (true, false, false, true), (false, true, false, true),
    (true, true, false, true), (true, false, true, true)]

def wsign : List (Fin 5) → Signs
  | [] => (false, false, false, false)
  | e :: es => xorSigns (edgeSign e) (wsign es)

theorem blockMask_xor (A B C D : Obj) (s t : Signs) (i : ℕ) :
    Bool.xor (blockMask A B C D s i) (blockMask A B C D t i) = blockMask A B C D (xorSigns s t) i := by
  unfold blockMask xorSigns; split_ifs <;> rfl

theorem edgeMask_eq (A B C D : Obj) (e : Fin 5) :
    edgeMask A B C D e = blockMask A B C D (edgeSign e) := by
  funext i
  fin_cases e <;>
  simp [edgeMask, edgeSign, tensorHom, concatMask, assocMask, identity, assocIso, signIso, blockMask,
    tensorObj] <;>
  rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem wordMask_eq (A B C D : Obj) (w : List (Fin 5)) :
    wordMask A B C D w = blockMask A B C D (wsign w) := by
  induction w with
  | nil => funext i; simp [wordMask, wsign, blockMask]
  | cons e es ih => funext i; simp only [wordMask, ih, edgeMask_eq, wsign, blockMask_xor]

theorem act_act {X : Obj} (m1 m2 : ℕ → Bool) (x : Tuple X) :
    act m1 (act m2 x) = act (fun i => Bool.xor (m1 i) (m2 i)) x := by
  funext i; simp only [act]
  by_cases h1 : m1 i = true <;> by_cases h2 : m2 i = true <;> simp [h1, h2]

end OMA.P_mo_242174

open OMA.P_mo_242174 OMA.S_mo_242174 CategoryTheory in
/-- Masks are bash-checked blockwise; the five edge masks are the sign vectors
1010,1001,0101,1101,1011 which span F₂⁴, so generated = all 16 sign families. -/
theorem OMA.solution : type_of% @OMA.S_mo_242174.main := by
  have hgen : generated = Set.range signFamily := by
    ext F; constructor
    · rintro ⟨w, rfl⟩
      exact ⟨wsign w, by funext A B C D; simp only [signFamily, wordMask_eq]⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w, wsign w = s := by
        rcases s with ⟨_|_, _|_, _|_, _|_⟩
        all_goals first
          | exact ⟨[], rfl⟩ | exact ⟨[3, 2], rfl⟩ | exact ⟨[1, 3], rfl⟩ | exact ⟨[0, 3, 2], rfl⟩
          | exact ⟨[1, 3, 2], rfl⟩ | exact ⟨[3, 2, 1, 3], rfl⟩ | exact ⟨[3, 2, 0, 3, 2], rfl⟩
          | exact ⟨[3, 2, 1, 3, 2], rfl⟩ | exact ⟨[1, 3, 0, 3, 2], rfl⟩ | exact ⟨[1, 3, 1, 3, 2], rfl⟩
          | exact ⟨[0, 3, 2, 1, 3, 2], rfl⟩ | exact ⟨[3, 2, 1, 3, 0, 3, 2], rfl⟩
          | exact ⟨[3, 2, 1, 3, 1, 3, 2], rfl⟩ | exact ⟨[3, 2, 0, 3, 2, 1, 3, 2], rfl⟩
          | exact ⟨[1, 3, 0, 3, 2, 1, 3, 2], rfl⟩ | exact ⟨[3, 2, 1, 3, 0, 3, 2, 1, 3, 2], rfl⟩
      exact ⟨w, by funext A B C D; simp only [signFamily, wordMask_eq, hw]⟩
  have hinj : ∀ A B C D : Obj, 0 < A.length → 0 < B.length → 0 < C.length → 0 < D.length →
      Function.Injective (fun s => signFamily s A B C D) := by
    intro A B C D hA hB hC hD s t hst
    have key : ∀ i (hi : i < (Flat A B C D).length),
        blockMask A B C D s i = blockMask A B C D t i := by
      intro i hi
      have h' : act (X := Flat A B C D) (blockMask A B C D s) (fun _ => (1 : ℤ)) ⟨i, hi⟩ =
          act (blockMask A B C D t) (fun _ => 1) ⟨i, hi⟩ :=
        congrArg (fun p : Equiv.Perm (Tuple (Flat A B C D)) => p (fun _ => 1) ⟨i, hi⟩) hst
      unfold act at h'
      revert h'
      cases blockMask A B C D s i <;> cases blockMask A B C D t i <;> norm_num
    have hl : (Flat A B C D).length = A.length + B.length + C.length + D.length := rfl
    have k1 := key 0 (by omega)
    have k2 := key A.length (by omega)
    have k3 := key (A.length + B.length) (by omega)
    have k4 := key (A.length + B.length + C.length) (by omega)
    simp only [blockMask] at k1 k2 k3 k4
    rcases s with ⟨s1, s2, s3, s4⟩; rcases t with ⟨t1, t2, t3, t4⟩
    simp only [hA, if_true, show ¬ A.length < A.length from lt_irrefl _, if_false,
      show A.length < A.length + B.length by omega,
      show ¬ A.length + B.length < A.length by omega,
      show ¬ A.length + B.length < A.length + B.length from lt_irrefl _,
      show A.length + B.length < A.length + B.length + C.length by omega,
      show ¬ A.length + B.length + C.length < A.length by omega,
      show ¬ A.length + B.length + C.length < A.length + B.length by omega,
      show ¬ A.length + B.length + C.length < A.length + B.length + C.length from lt_irrefl _,
      show A.length + B.length + C.length < A.length + B.length + C.length + D.length by omega]
      at k1 k2 k3 k4
    rw [k1, k2, k3, k4]
  refine ⟨?_, ?_, ?_, ?_, ?_, hgen, ?_, hinj, ?_⟩
  · refine ⟨{
        toMonoidalCategoryStruct := signTensor
        tensorHom_def := ?_
        id_tensorHom_id := ?_
        tensorHom_comp_tensorHom := ?_
        whiskerLeft_id := ?_
        id_whiskerRight := ?_
        associator_naturality := ?_
        leftUnitor_naturality := ?_
        rightUnitor_naturality := ?_
        pentagon := ?_
        triangle := ?_ }, rfl⟩
    · intro X1 Y1 X2 Y2 f g; apply SignHom.ext_mask; funext i
      have hf := f.sameLength
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      simp only [hf]
      split_ifs <;> simp
    · intro X1 X2; apply SignHom.ext_mask; funext i
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      split_ifs <;> rfl
    · intro X1 Y1 Z1 X2 Y2 Z2 f1 f2 g1 g2; apply SignHom.ext_mask; funext i
      have hf := f1.sameLength
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      simp only [hf]
      split_ifs <;> rfl
    · intro X Y; apply SignHom.ext_mask; funext i
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      split_ifs <;> rfl
    · intro X Y; apply SignHom.ext_mask; funext i
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      split_ifs <;> rfl
    · intro X1 X2 X3 Y1 Y2 Y3 f1 f2 f3; apply SignHom.ext_mask; funext i
      have h1 := f1.sameLength; have h2 := f2.sameLength; have h3 := f3.sameLength
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      simp only [h1, h2, h3]
      by_cases a1 : i < Y1.length
      · simp [a1, show i < Y1.length + Y2.length by omega, Bool.xor_comm]
      · by_cases a2 : i < Y1.length + Y2.length
        · simp [a1, a2, show i - Y1.length < Y2.length by omega, Bool.xor_comm]
        · simp [a1, a2, show ¬ i - Y1.length < Y2.length by omega, Nat.sub_sub, Bool.xor_comm]
    · intro X Y f; apply SignHom.ext_mask; funext i
      have hf := f.sameLength
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      simp only [hf]
      simp [Bool.xor_comm]
    · intro X Y f; apply SignHom.ext_mask; funext i
      have hf := f.sameLength
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      simp only [hf]
      by_cases hi : i < Y.length
      · simp [hi, Bool.xor_comm]
      · have := f.outside i (by omega)
        simp [hi, this]
    · intro W X Y Z; apply SignHom.ext_mask; funext i
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      rcases Nat.lt_or_ge i W.length with h1 | h1 <;>
      rcases Nat.lt_or_ge i (W.length + X.length) with h2 | h2 <;>
      rcases Nat.lt_or_ge i (W.length + X.length + Y.length) with h3 | h3 <;>
      rcases Nat.lt_or_ge i (W.length + X.length + Y.length + Z.length) with h4 | h4
      all_goals (try have e : ∀ c, (i - W.length < c ↔ i < W.length + c) := fun c => by omega)
      all_goals (try have e2 : ∀ c, (c ≤ i - W.length ↔ W.length + c ≤ i) := fun c => by omega)
      all_goals simp only [Nat.add_assoc] at *
      all_goals first | omega | simp (disch := omega) [decide_eq_true, decide_eq_false]
    · intro X Y; apply SignHom.ext_mask; funext i
      repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
      rcases Nat.lt_or_ge i X.length with h1 | h1 <;>
      rcases Nat.lt_or_ge i (X.length + Y.length) with h2 | h2
      all_goals (try have e : ∀ c, (i - X.length < c ↔ i < X.length + c) := fun c => by omega)
      all_goals first | omega | simp (disch := omega) [decide_eq_true, decide_eq_false]
  · intro X Y Z; simp [tensorObj, Nat.add_assoc]
  · intro X Y Z X' Y' Z' f g h
    funext i
    simp only [tensorHom, concatMask, tensorObj]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · intro X Y f g x y
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [act, Fin.append_left, tensorHom, concatMask]
    · simp [act, Fin.append_right, tensorHom, concatMask]
  · intro A B C D
    apply SignHom.ext_mask
    funext i
    repeat (first | simp only [CategoryStruct.comp] | simp only [compose] | simp only [CategoryStruct.id] | simp only [identity] | simp only [MonoidalCategoryStruct.tensorHom] | simp only [MonoidalCategoryStruct.whiskerRight] | simp only [MonoidalCategoryStruct.whiskerLeft] | simp only [MonoidalCategoryStruct.associator] | simp only [MonoidalCategoryStruct.leftUnitor] | simp only [MonoidalCategoryStruct.rightUnitor] | simp only [MonoidalCategoryStruct.tensorObj] | simp only [MonoidalCategoryStruct.tensorUnit] | simp only [signTensor] | simp only [assocIso] | simp only [leftUnit] | simp only [rightUnit] | simp only [signIso] | simp only [tensorHom] | simp only [concatMask] | simp only [assocMask] | simp only [tensorObj] | simp only [unitObj])
    rcases Nat.lt_or_ge i A.length with h1 | h1 <;>
    rcases Nat.lt_or_ge i (A.length + B.length) with h2 | h2 <;>
    rcases Nat.lt_or_ge i (A.length + B.length + C.length) with h3 | h3 <;>
    rcases Nat.lt_or_ge i (A.length + B.length + C.length + D.length) with h4 | h4
    all_goals (try have e : ∀ c, (i - A.length < c ↔ i < A.length + c) := fun c => by omega)
    all_goals (try have e2 : ∀ c, (c ≤ i - A.length ↔ A.length + c ≤ i) := fun c => by omega)
    all_goals simp only [Nat.add_assoc] at *
    all_goals first | omega | simp (disch := omega) [decide_eq_true, decide_eq_false]
  · intro A B C D s t
    ext x i
    change act (blockMask A B C D (xorSigns s t)) x i =
      act (blockMask A B C D s) (act (blockMask A B C D t) x) i
    rw [act_act]; simp only [blockMask_xor]
  · rw [hgen, Set.ncard_range_of_injective]
    · simp
    · intro s t h
      exact hinj ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩ one_pos one_pos one_pos one_pos (congrFun (congrFun (congrFun
        (congrFun h ⟨1⟩) ⟨1⟩) ⟨1⟩) ⟨1⟩)
