import OMAStatements.S_mo_266702
import Mathlib

namespace OMA.P_mo_266702
open OMA.S_mo_266702

variable {L : Type*} [Field L]

def mkR (φ : L → L) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y) (hinv : ∀ x, φ (φ x) = x) : L →+* L :=
  have h0 : φ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    linear_combination -h
  have h1 : φ 1 = 1 := by
    have h := hmul 1 1
    rw [mul_one] at h
    by_contra hne
    have hz : φ 1 = 0 := by
      have : φ 1 * (φ 1 - 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd (sub_eq_zero.1 h') hne
    have := hinv 1
    rw [hz, h0] at this
    exact zero_ne_one this
  { toFun := φ, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd }

lemma cocycle (R : L →+* L) (hinv : ∀ x, R (R x) = x) (a b : L)
    (h : ∀ z, a * R (a * R z + b) + b = z) : a * R a = 1 ∧ a * R b + b = 0 := by
  have h0 := h 0
  have h1 := h 1
  simp only [map_add, map_mul, map_zero, map_one, hinv, mul_zero, zero_add, mul_one] at h0 h1
  exact ⟨by linear_combination h1 - h0, h0⟩

def kap (R : L →+* L) (w : L) : L := w / (w - R w)

lemma kap_add (R : L →+* L) (hinv : ∀ x, R (R x) = x) (w : L) (hw : R w ≠ w) :
    kap R w + R (kap R w) = 1 := by
  have ht : w - R w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have ht' : R w - w ≠ 0 := sub_ne_zero.2 hw
  simp only [kap, map_div₀, map_sub, hinv]
  rw [div_add_div _ _ ht ht', div_eq_one_iff_eq (mul_ne_zero ht ht')]
  ring

open Classical in
noncomputable def U (R : L →+* L) (w a : L) : L := if 1 + a = 0 then w - R w else 1 + a

lemma U_ne (R : L →+* L) (w : L) (hw : R w ≠ w) (a : L) : U R w a ≠ 0 := by
  unfold U
  split_ifs with h
  · exact sub_ne_zero.2 (Ne.symm hw)
  · exact h

lemma U_fix (R : L →+* L) (hinv : ∀ x, R (R x) = x) (w a : L) (ha : a * R a = 1) :
    a * R (U R w a) = U R w a := by
  unfold U
  split_ifs with h
  · have : a = -1 := by linear_combination h
    subst this
    rw [map_sub, hinv]
    ring
  · rw [map_add, map_one]
    linear_combination ha

lemma fwd (R : L →+* L) (hinv : ∀ x, R (R x) = x) (w : L) (hw : R w ≠ w) (a b u : L)
    (e1 : a * R u = u) (e2 : a * R b + b = 0) (y : L) :
    a * R (u * y + kap R w * b) + b = u * R y + kap R w * b := by
  have e3 := kap_add R hinv w hw
  rw [map_add, map_mul, map_mul]
  linear_combination R y * e1 + R (kap R w) * e2 - b * e3

lemma mdc (u c : L) (hu : u ≠ 0) : u * (c / u) = c := by field_simp

lemma bwd (R : L →+* L) (hinv : ∀ x, R (R x) = x) (w : L) (hw : R w ≠ w) (a b u : L)
    (hu : u ≠ 0) (e1 : a * R u = u) (e2 : a * R b + b = 0) (x : L) (hx : a * R x + b = x) :
    R ((x - kap R w * b) / u) = (x - kap R w * b) / u := by
  have hy : u * ((x - kap R w * b) / u) = x - kap R w * b := mdc _ _ hu
  have f1 : R u * R ((x - kap R w * b) / u) = R x - R (kap R w) * R b := by
    rw [← map_mul, hy, map_sub, map_mul]
  have e3 := kap_add R hinv w hw
  apply mul_left_cancel₀ hu
  linear_combination a * f1 - R ((x - kap R w * b) / u) * e1 + hx - R (kap R w) * e2
    + b * e3 - hy

lemma tf1 {n : ℕ} (G : (Fin n → L) → (Fin n → L))
    (hG : ∀ (i : Fin n) (x y : Fin n → L), (∀ j : Fin n, j.val < i.val → x j = y j) →
      G x i = G y i) :
    ∀ (k : ℕ) (x y : Fin n → L) (i : Fin n), i.val < k → G^[k] x i = G^[k] y i := by
  intro k
  induction k with
  | zero => intro x y i hi; omega
  | succ k ih =>
    intro x y i hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply hG
    intro j hj
    exact ih x y j (by omega)

lemma tf2 {n : ℕ} (G : (Fin n → L) → (Fin n → L))
    (hG : ∀ (i : Fin n) (x y : Fin n → L), (∀ j : Fin n, j.val < i.val → x j = y j) →
      G x i = G y i) : G (G^[n] 0) = G^[n] 0 := by
  funext i
  rw [← Function.iterate_succ_apply' G n 0, Function.iterate_succ_apply]
  exact tf1 G hG n _ _ i i.2

lemma tf3 {n : ℕ} (G : (Fin n → L) → (Fin n → L))
    (hG : ∀ (i : Fin n) (x y : Fin n → L), (∀ j : Fin n, j.val < i.val → x j = y j) →
      G x i = G y i) (x : Fin n → L) (hx : G x = x) : x = G^[n] 0 := by
  have h := Function.iterate_fixed hx n
  funext i
  rw [← h]
  exact tf1 G hG n x 0 i i.2

noncomputable def Gm {n : ℕ} (R : L →+* L) (w : L) (a : Fin n → L) (f : (i : Fin n) → (Fin n → L) → L)
    (y : Fin n → L) (x : Fin n → L) : Fin n → L :=
  fun i => U R w (a i) * y i + kap R w * f i x

end OMA.P_mo_266702

open OMA.S_mo_266702 OMA.P_mo_266702 in
/-- Explicit Hilbert 90: u = 1+a (or w-φw when a=-1) and κ = w/(w-φw) give ψ(y) = u y + κ b;
for triangular maps the same coordinatewise formula defines a triangular fixed-point
system solved by n iterations; the F₄ facts are finite checks. -/
theorem OMA.solution : type_of% @OMA.S_mo_266702.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ φ hadd hmul hinv ⟨w, hw⟩ a b hF
    let R := mkR φ hadd hmul hinv
    have hinv' : ∀ x, R (R x) = x := hinv
    have hw' : R w ≠ w := hw
    have hF' : ∀ z, a * R (a * R z + b) + b = z := hF
    obtain ⟨e0, e2⟩ := cocycle R hinv' a b hF'
    have e1 := U_fix R hinv' w a e0
    have hU := U_ne R w hw' a
    have huv : U R w a * (kap R w * b / U R w a) = kap R w * b := mdc _ _ hU
    refine ⟨⟨e0, e2⟩, U R w a, kap R w * b / U R w a, hU, ?_, ?_⟩
    · intro y
      rw [huv]
      exact (fwd R hinv' w hw' a b _ e1 e2 y).symm
    · refine ⟨fun y => ⟨U R w a * y.1 + U R w a * (kap R w * b / U R w a), ?_⟩, ?_, ?_⟩
      · rw [huv]
        have h := fwd R hinv' w hw' a b _ e1 e2 y.1
        have hy : R y.1 = y.1 := y.2
        rw [hy] at h
        exact h
      · intro y y' h
        apply Subtype.ext
        have h2 := congrArg Subtype.val h
        simp only at h2
        exact mul_left_cancel₀ hU (add_right_cancel h2)
      · rintro ⟨x, hx⟩
        have hx' : a * R x + b = x := hx
        refine ⟨⟨(x - kap R w * b) / U R w a, bwd R hinv' w hw' a b _ hU e1 e2 x hx'⟩, ?_⟩
        apply Subtype.ext
        simp only
        rw [huv, mdc _ _ hU]
        ring
  · intro L _ φ hadd hmul hinv ⟨w, hw⟩ n a f hf hT
    let R := mkR φ hadd hmul hinv
    have hinv' : ∀ x, R (R x) = x := hinv
    have hw' : R w ≠ w := hw
    have PL : ∀ (x : Fin n → L) (i : Fin n),
        (∀ j : Fin n, j.val < i.val → triFrob φ a f x j = x j) →
        a i * R (a i) = 1 ∧ a i * R (f i x) + f i x = 0 := by
      intro x i hpre
      apply cocycle R hinv' (a i) (f i x)
      intro z
      have hx' : ∀ j : Fin n, j.val < i.val → Function.update x i z j = x j := by
        intro j hj
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega))]
      have hfx : f i (Function.update x i z) = f i x := hf i _ _ hx'
      have hTx : ∀ j : Fin n, j.val < i.val →
          triFrob φ a f (Function.update x i z) j = x j := by
        intro j hj
        rw [← hpre j hj]
        simp only [triFrob]
        rw [hx' j hj, hf j (Function.update x i z) x (fun k hk => hx' k (by omega))]
      have h := congrFun (hT (Function.update x i z)) i
      rw [show triFrob φ a f (triFrob φ a f (Function.update x i z)) i =
          a i * φ (triFrob φ a f (Function.update x i z) i) +
            f i (triFrob φ a f (Function.update x i z)) from rfl] at h
      rw [hf i _ x hTx] at h
      have hTi : triFrob φ a f (Function.update x i z) i = a i * φ z + f i x := by
        simp only [triFrob, Function.update_self, hfx]
      rw [hTi, Function.update_self] at h
      exact h
    have hG : ∀ (y : Fin n → L) (i : Fin n) (x x' : Fin n → L),
        (∀ j : Fin n, j.val < i.val → x j = x' j) → Gm R w a f y x i = Gm R w a f y x' i := by
      intro y i x x' h
      simp only [Gm]
      rw [hf i x x' h]
    have fixT : ∀ (y : Fin n → {y : L // φ y = y}) (x : Fin n → L),
        Gm R w a f (fun i => (y i).1) x = x → triFrob φ a f x = x := by
      intro y x hx
      have key : ∀ m : ℕ, ∀ i : Fin n, i.val = m → triFrob φ a f x i = x i := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro i hi
          obtain ⟨e0, e2⟩ := PL x i (fun j hj => ih j.val (by omega) j rfl)
          have e1 := U_fix R hinv' w (a i) e0
          have hxi : x i = U R w (a i) * (y i).1 + kap R w * f i x := (congrFun hx i).symm
          show a i * φ (x i) + f i x = x i
          rw [hxi]
          have h := fwd R hinv' w hw' (a i) (f i x) _ e1 e2 (y i).1
          have hy : R (y i).1 = (y i).1 := (y i).2
          rw [hy] at h
          exact h
      funext i
      exact key i.val i rfl
    refine ⟨fun y => ⟨(Gm R w a f (fun i => (y i).1))^[n] 0,
      fixT y _ (tf2 _ (hG (fun i => (y i).1)))⟩, ?_, ?_⟩
    · intro y y' h
      have h2 := congrArg Subtype.val h
      simp only at h2
      funext i
      apply Subtype.ext
      have a1 := congrFun (tf2 _ (hG (fun i => (y i).1))) i
      have a2 := congrFun (tf2 _ (hG (fun i => (y' i).1))) i
      rw [← h2] at a2
      simp only [Gm] at a1 a2
      exact mul_left_cancel₀ (U_ne R w hw' (a i)) (by linear_combination a1 - a2)
    · rintro ⟨x, hx⟩
      have hfix : ∀ i, (R ((x i - kap R w * f i x) / U R w (a i))) =
          (x i - kap R w * f i x) / U R w (a i) := by
        intro i
        obtain ⟨e0, e2⟩ := PL x i (fun j _ => congrFun hx j)
        exact bwd R hinv' w hw' (a i) (f i x) _ (U_ne R w hw' (a i))
          (U_fix R hinv' w (a i) e0) e2 (x i) (congrFun hx i)
      refine ⟨fun i => ⟨(x i - kap R w * f i x) / U R w (a i), hfix i⟩, ?_⟩
      apply Subtype.ext
      simp only
      symm
      apply tf3 _ (hG _)
      funext i
      simp only [Gm]
      rw [mdc _ _ (U_ne R w hw' (a i))]
      ring
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    have hc : Fintype.card (Fin 2 × Fin 2) =
        Fintype.card {p : Fin 4 × Fin 4 // f4F1 p.1 = p.1 ∧ f4F2 p.1 p.2 = p.2} := by
      decide
    exact ⟨Fintype.equivOfCardEq hc, (Fintype.equivOfCardEq hc).injective,
      (Fintype.equivOfCardEq hc).surjective⟩
