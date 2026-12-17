import OMAStatements.S_mo_389746
import Mathlib

namespace OMA.P_mo_389746
open OMA.S_mo_389746

@[simp] theorem cb0 (b : Bool) (w : CantorWord) : consBit b w 0 = b := rfl
@[simp] theorem cbs (b : Bool) (w : CantorWord) (n : Nat) : consBit b w (n + 1) = w n := rfl
@[simp] theorem tail_cb (b : Bool) (w : CantorWord) : tailWord (consBit b w) = w := rfl
@[simp] theorem tw (w : CantorWord) (n : Nat) : tailWord w n = w (n + 1) := rfl

theorem cb_tail (w : CantorWord) (b : Bool) (h : w 0 = b) : consBit b (tailWord w) = w := by
  funext n; cases n <;> simp [h]

theorem x0inv_x0 (w : CantorWord) : thompsonX0Inv (thompsonX0 w) = w := by
  funext n
  cases h0 : w 0 <;> cases h1 : w 1 <;> rcases n with _ | _ | n <;>
    simp [thompsonX0, thompsonX0Inv, h0, h1]

theorem x0_x0inv (w : CantorWord) : thompsonX0 (thompsonX0Inv w) = w := by
  funext n
  cases h0 : w 0 <;> cases h1 : w 1 <;> rcases n with _ | _ | n <;>
    simp [thompsonX0, thompsonX0Inv, h0, h1]

theorem inv_x : ∀ n w, thompsonXInv n (thompsonX n w) = w
  | 0, w => x0inv_x0 w
  | n + 1, w => by
    cases h0 : w 0
    · simp [thompsonX, thompsonXInv, h0]
    · simp [thompsonX, thompsonXInv, h0, inv_x n, cb_tail w true h0]

theorem x_inv : ∀ n w, thompsonX n (thompsonXInv n w) = w
  | 0, w => x0_x0inv w
  | n + 1, w => by
    cases h0 : w 0
    · simp [thompsonX, thompsonXInv, h0]
    · simp [thompsonX, thompsonXInv, h0, x_inv n, cb_tail w true h0]

theorem rel : ∀ k n w, k < n → thompsonXInv k (thompsonX n (thompsonX k w)) = thompsonX (n + 1) w
  | 0, 0, w, h => absurd h (by omega)
  | 0, n + 1, w, _ => by
    funext i
    cases h0 : w 0 <;> cases h1 : w 1
    · rcases i with _ | i <;> simp [thompsonX, thompsonXInv, thompsonX0, thompsonX0Inv, h0, h1]
    · rcases i with _ | i <;> simp [thompsonX, thompsonXInv, thompsonX0, thompsonX0Inv, h0, h1]
    · rcases i with _ | _ | i <;> simp [thompsonX, thompsonXInv, thompsonX0, thompsonX0Inv, h0, h1]
    · rcases i with _ | _ | i <;> simp [thompsonX, thompsonXInv, thompsonX0, thompsonX0Inv, h0, h1]
  | k + 1, 0, w, h => absurd h (by omega)
  | k + 1, n + 1, w, h => by
    have ih := rel k n (tailWord w) (by omega)
    cases h0 : w 0
    · simp [thompsonX, thompsonXInv, h0]
    · have e1 : thompsonX (k+1) w = consBit true (thompsonX k (tailWord w)) := by simp [thompsonX, h0]
      have e2 : ∀ v, thompsonX (n+1) (consBit true v) = consBit true (thompsonX n v) := fun v => by
        simp [thompsonX]
      have e3 : ∀ v, thompsonXInv (k+1) (consBit true v) = consBit true (thompsonXInv k v) := fun v => by
        simp [thompsonXInv]
      have e4 : thompsonX (n+1+1) w = consBit true (thompsonX (n+1) (tailWord w)) := by
        simp [thompsonX, h0]
      rw [e1, e2, e3, ih, e4]

theorem embed_comm (f g : CantorWord → CantorWord) (w : CantorWord) :
    embedLeft f (embedRight g w) = embedRight g (embedLeft f w) := by
  cases h0 : w 0 <;> simp [embedLeft, embedRight, h0]

theorem embedRight_comp (F G : CantorWord → CantorWord) (w : CantorWord) :
    embedRight F (embedRight G w) = embedRight (fun v => F (G v)) w := by
  cases h0 : w 0 <;> simp [embedRight, h0]

theorem embedLeft_comp (F G : CantorWord → CantorWord) (w : CantorWord) :
    embedLeft F (embedLeft G w) = embedLeft (fun v => F (G v)) w := by
  cases h0 : w 0 <;> simp [embedLeft, h0]

theorem cyl_comm : ∀ j k (f g : CantorWord → CantorWord) (hfg : ∀ v, f (g v) = g (f v)) w,
    cylShift j f (cylShift k g w) = cylShift k g (cylShift j f w)
  | 0, 0, f, g, hfg, w => by
    simp only [cylShift, embedLeft_comp]; congr 1; funext v; exact hfg v
  | 0, k + 1, f, g, _, w => by simp only [cylShift]; exact embed_comm _ _ w
  | j + 1, 0, f, g, _, w => by simp only [cylShift]; exact (embed_comm _ _ w).symm
  | j + 1, k + 1, f, g, hfg, w => by
    simp only [cylShift, embedRight_comp]; congr 1; funext v; exact cyl_comm j k f g hfg v

def pk : Nat → CantorWord → CantorWord
  | 0, u => consBit false u
  | k + 1, u => consBit true (pk k u)

theorem cyl_pk : ∀ k (f : CantorWord → CantorWord) u, cylShift k f (pk k u) = pk k (f u)
  | 0, f, u => by simp [cylShift, pk, embedLeft]
  | k + 1, f, u => by simp [cylShift, pk, embedRight, cyl_pk k]

theorem pk_at : ∀ k u j, pk k u (k + 1 + j) = u j
  | 0, u, j => by simp [pk, Nat.add_comm 1 j]
  | k + 1, u, j => by
    rw [show k + 1 + 1 + j = (k + 1 + j) + 1 by omega]; simp [pk, pk_at k]

theorem iter_pk (k : Nat) (u : CantorWord) : ∀ m,
    iterMap (commGen k) m (pk k u) = pk k (iterMap thompsonX0 m u)
  | 0 => rfl
  | m + 1 => by rw [iterMap, iter_pk k u m]; simp only [commGen, cyl_pk]; rfl

def u0 : CantorWord := consBit false (fun _ => true)

theorem iter0 : ∀ m, iterMap thompsonX0 m u0 0 = false ∧
    ∀ v, iterMap thompsonX0 (m + 1) v = thompsonX0 (iterMap thompsonX0 m v)
  | 0 => ⟨rfl, fun _ => rfl⟩
  | m + 1 => ⟨by
      have h := (iter0 m).1
      simp [iterMap, thompsonX0, h], fun _ => rfl⟩

theorem iterAt : ∀ m, iterMap thompsonX0 m u0 m = false
  | 0 => rfl
  | m + 1 => by
    have h := (iter0 m).1
    simp only [iterMap, thompsonX0, h, if_true]
    exact iterAt m

theorem infOrder (k m : Nat) (hm : 0 < m) : ∃ w : CantorWord, iterMap (commGen k) m w ≠ w := by
  refine ⟨pk k u0, fun h => ?_⟩
  rw [iter_pk] at h
  have := congrFun h (k + 1 + m)
  rw [pk_at, pk_at, iterAt] at this
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [u0] at this

/-! Trees -/

theorem leaf_caret : ∀ T : BinTree, leafCount T = caretCount T + 1
  | .leaf => rfl
  | .node l r => by simp [leafCount, caretCount, leaf_caret l, leaf_caret r]; omega

theorem exp_count : ∀ (T : BinTree) (j : Nat), j < leafCount T →
    leafCount (expandLeaf T j) = leafCount T + 1
  | .leaf, 0, _ => rfl
  | .leaf, _ + 1, h => by simp [leafCount] at h
  | .node l r, j, hj => by
    unfold expandLeaf
    by_cases h : j < leafCount l
    · simp only [h, if_true, leafCount]; rw [exp_count l j h]; omega
    · simp only [h, if_false, leafCount]
      have hr : j - leafCount l < leafCount r := by simp [leafCount] at hj; omega
      rw [exp_count r _ hr]; omega

theorem leaf_pos : ∀ T : BinTree, 0 < leafCount T
  | .leaf => by simp [leafCount]
  | .node l r => by have := leaf_pos l; simp [leafCount]; omega

theorem exp_left : ∀ (T : BinTree) (j : Nat), j < leafCount T →
    leftDepth (expandLeaf T j) = leftDepth T + (if j = 0 then 1 else 0)
  | .leaf, 0, _ => rfl
  | .leaf, _ + 1, h => by simp [leafCount] at h
  | .node l r, j, hj => by
    unfold expandLeaf
    by_cases h : j < leafCount l
    · simp only [h, if_true, leftDepth]; rw [exp_left l j h]; omega
    · have := leaf_pos l
      simp only [h, if_false, leftDepth]
      have : j ≠ 0 := by omega
      simp [this]

theorem exp_right : ∀ (T : BinTree) (j : Nat), j < leafCount T →
    rightDepth (expandLeaf T j) = rightDepth T + (if j + 1 = leafCount T then 1 else 0)
  | .leaf, 0, _ => rfl
  | .leaf, _ + 1, h => by simp [leafCount] at h
  | .node l r, j, hj => by
    unfold expandLeaf
    have := leaf_pos r
    by_cases h : j < leafCount l
    · simp only [h, if_true, rightDepth, leafCount]
      have : j + 1 ≠ leafCount l + leafCount r := by omega
      simp [this]
    · simp only [h, if_false, rightDepth]
      have hlc : leafCount (BinTree.node l r) = leafCount l + leafCount r := rfl
      have hr : j - leafCount l < leafCount r := by simp [leafCount] at hj; omega
      rw [exp_right r _ hr]
      simp only [leafCount] at hj
      by_cases hc : j + 1 = leafCount l + leafCount r
      · rw [if_pos (by omega : j - leafCount l + 1 = leafCount r),
          if_pos (by rw [hlc]; exact hc : j + 1 = leafCount (BinTree.node l r))]; try omega
      · rw [if_neg (by omega : ¬ j - leafCount l + 1 = leafCount r),
          if_neg (by rw [hlc]; exact hc : ¬ j + 1 = leafCount (BinTree.node l r))]; try omega

theorem dl_len : ∀ T : BinTree, (depthList T).length = leafCount T
  | .leaf => rfl
  | .node l r => by simp [depthList, leafCount, dl_len l, dl_len r]

theorem exp_dl : ∀ (T : BinTree) (i : Nat), i < leafCount T → ∀ j : Nat,
    (depthList (expandLeaf T i))[j]? =
      if j < i then (depthList T)[j]?
      else if j ≤ i + 1 then ((depthList T)[i]?).map (· + 1)
      else (depthList T)[j - 1]?
  | .leaf, 0, _, j => by
    rcases j with _ | _ | j <;> simp [expandLeaf, depthList]
  | .leaf, _ + 1, h, _ => by simp [leafCount] at h
  | .node l r, i, hi, j => by
    have hl := dl_len l
    have hr := dl_len r
    have hpl := leaf_pos l
    simp only [leafCount] at hi
    unfold expandLeaf
    by_cases h : i < leafCount l
    · simp only [h, if_true, depthList]
      have ih := exp_dl l i h
      have hel := dl_len (expandLeaf l i)
      rw [exp_count l i h] at hel
      simp only [List.getElem?_append, List.length_map, List.getElem?_map, hel, hl, ih]
      split_ifs <;> (try simp) <;> first | omega | (congr 2; omega) | (congr 3; omega) | skip
    · simp only [h, if_false, depthList]
      have hr2 : i - leafCount l < leafCount r := by omega
      have ih := exp_dl r _ hr2
      have her := dl_len (expandLeaf r (i - leafCount l))
      rw [exp_count r _ hr2] at her
      simp only [List.getElem?_append, List.length_map, List.getElem?_map, her, hl, hr, ih]
      split_ifs <;> (try simp) <;> first | omega | (congr 2; omega) | (congr 3; omega) | skip


theorem parity (P : TreePair) (i : Nat) (hi : i < leafCount P.top) (hA : depthParityAligned P) :
    depthParityAligned (stabilize P i hi) := by
  have hib : i < leafCount P.bot := P.balanced ▸ hi
  have hA' : ∀ j : Nat, ((depthList P.top)[j]?.getD 0) % 2 = ((depthList P.bot)[j]?.getD 0) % 2 := by
    intro j; have := hA j; simpa [List.getD_eq_getElem?_getD] using this
  intro j
  simp only [stabilize, List.getD_eq_getElem?_getD]
  rw [exp_dl _ i hi j, exp_dl _ i hib j]
  split_ifs
  · exact hA' j
  · have ht : i < (depthList P.top).length := by rw [dl_len]; exact hi
    have hb : i < (depthList P.bot).length := by rw [dl_len]; exact hib
    have := hA' i
    rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hb] at this ⊢
    simp only [Option.map_some, Option.getD_some] at this ⊢
    omega
  · exact hA' (j - 1)

def lcomb : Nat → BinTree
  | 0 => .leaf
  | x + 1 => .node (lcomb x) .leaf

def rcomb : Nat → BinTree
  | 0 => .leaf
  | y + 1 => .node .leaf (rcomb y)

theorem lcomb_ld : ∀ x, leftDepth (lcomb x) = x ∧ leafCount (lcomb x) = x + 1
  | 0 => ⟨rfl, rfl⟩
  | x + 1 => by
    have := lcomb_ld x
    simp [lcomb, leftDepth, leafCount, this.1, this.2]; omega

theorem rcomb_rd : ∀ y, rightDepth (rcomb y) = y ∧ leafCount (rcomb y) = y + 1
  | 0 => ⟨rfl, rfl⟩
  | y + 1 => by
    have := rcomb_rd y
    simp [rcomb, rightDepth, leafCount, this.1, this.2]; omega

def tri (x m y : Nat) : BinTree := .node (lcomb x) (.node (rcomb m) (rcomb y))

theorem tri_props (x m y : Nat) : leftDepth (tri x m y) = 1 + x ∧
    rightDepth (tri x m y) = 1 + (1 + y) ∧ leafCount (tri x m y) = (x + 1) + ((m + 1) + (y + 1)) := by
  simp [tri, leftDepth, rightDepth, leafCount, (lcomb_ld x).1, (lcomb_ld x).2, (rcomb_rd y).1,
    (rcomb_rd y).2, (rcomb_rd m).2]

theorem surj (a b : Int) : ∃ P : TreePair, leftSlope P = a ∧ rightSlope P = b := by
  refine ⟨⟨tri a.toNat ((-a).toNat + (-b).toNat) b.toNat,
    tri (-a).toNat (a.toNat + b.toNat) (-b).toNat, ?_⟩, ?_, ?_⟩
  · rw [(tri_props _ _ _).2.2, (tri_props _ _ _).2.2]; omega
  · simp only [leftSlope, (tri_props _ _ _).1]; push_cast; omega
  · simp only [rightSlope, (tri_props _ _ _).2.1]; push_cast; omega

end OMA.P_mo_389746

open OMA.P_mo_389746 OMA.S_mo_389746 in
/-- Generators act by explicit prefix rewriting (relations by case analysis on leading bits and
induction); cylinder embeddings have disjoint supports; tree facts by induction on trees and an
explicit description of the depth list after caret insertion; slopes realized by comb trees. -/
theorem OMA.solution : type_of% @OMA.S_mo_389746.main := by
  refine ⟨inv_x, x_inv, rel, ?_, embed_comm, fun n w => rfl,
    fun j k w => cyl_comm j k _ _ (fun _ => rfl) w, infOrder, leaf_caret, ?_, ?_, surj⟩
  · refine ⟨fun i => decide (i < 2), fun h => ?_⟩
    have := congrFun h 0
    simp [thompsonX, thompsonX0] at this
  · intro P
    have h1 := leaf_caret P.top
    have h2 := leaf_caret P.bot
    have h3 := P.balanced
    simp only [signedEdgeSum]; omega
  · intro P i hi
    have hib : i < leafCount P.bot := P.balanced ▸ hi
    refine ⟨exp_count _ i hi, ?_, ?_, parity P i hi⟩
    · simp only [leftSlope, stabilize]
      rw [exp_left _ i hi, exp_left _ i hib]; push_cast; ring
    · simp only [rightSlope, stabilize]
      rw [exp_right _ i hi, exp_right _ i hib, P.balanced]; push_cast; ring
