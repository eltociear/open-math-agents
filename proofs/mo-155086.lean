import OMAStatements.S_mo_155086
import Mathlib

/-! Bilinear-algebra bookkeeping: perfectness kills the mixed part of a cocycle on `Z × S`;
the KKS form is a cocycle with kernel the centralizer; on `so(3)` every alternating bilinear form
is `w · (x × y)`; the standard torus form is nondegenerate and an odd skew matrix is singular. -/

namespace OMA.Sol155086
open OMA.S_mo_155086 Finset

section Bil
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma B0l {B : V → V → ℝ} (h : IsBilinear B) (y : V) : B 0 y = 0 := by
  have := h.2.1 0 0 y; simpa using this

lemma B0r {B : V → V → ℝ} (h : IsBilinear B) (x : V) : B x 0 = 0 := by
  have := h.2.2.2 0 x 0; simpa using this

lemma Bsuml {B : V → V → ℝ} (h : IsBilinear B) {ι : Type*} (s : Finset ι) (f : ι → V) (y : V) :
    B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B0l h]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.1, ih]

lemma Bsumr {B : V → V → ℝ} (h : IsBilinear B) {ι : Type*} (s : Finset ι) (f : ι → V) (x : V) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B0r h]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.2.2.1, ih]

lemma Banti {B : V → V → ℝ} (h : IsBilinear B) (halt : ∀ x, B x x = 0) (x y : V) :
    B x y = - B y x := by
  have := halt (x + y)
  rw [h.1, h.2.2.1, h.2.2.1, halt, halt] at this
  linarith

end Bil

section Br
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma br0l {br : V → V → V} (h : IsLieBracket br) (y : V) : br 0 y = 0 := by
  have := h.2.1 0 0 y; simpa using this

lemma br0r {br : V → V → V} (h : IsLieBracket br) (x : V) : br x 0 = 0 := by
  have := h.2.2.2.1 0 x 0; simpa using this

lemma brneg_r {br : V → V → V} (h : IsLieBracket br) (x y : V) : br x (-y) = - br x y := by
  have := h.2.2.2.1 (-1) x y; simpa using this

lemma branti {br : V → V → V} (h : IsLieBracket br) (x y : V) : br x y = - br y x := by
  have := h.2.2.2.2.1 (x + y)
  rw [h.1, h.2.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.1] at this
  rw [eq_neg_iff_add_eq_zero]
  simpa using this

/-- Part 2 of the statement. -/
lemma part2 (S : Type) [AddCommGroup S] [Module ℝ S] (br : S → S → S) (g : S → S → ℝ)
    (hbr : IsLieBracket br) (hg : IsAdInvariantInner br g) :
      (∀ w : S, IsCE2Cocycle br (kksForm br g w)) ∧
      (∀ w x : S, x ∈ sympKernel (kksForm br g w) ↔ br w x = 0) ∧
      (∀ w h x y : S, br w h = 0 →
        kksForm br g w (br h x) y + kksForm br g w x (br h y) = 0) ∧
      ((∃ s : S, s ≠ 0) → ∀ w : S, ∃ x : S, x ≠ 0 ∧ x ∈ sympKernel (kksForm br g w)) := by
  obtain ⟨hgb, hgs, hgn, hgi⟩ := hg
  have hker : ∀ w x : S, x ∈ sympKernel (kksForm br g w) ↔ br w x = 0 := by
    intro w x
    simp only [sympKernel, kksForm, Set.mem_setOf_eq]
    constructor
    · intro hx
      apply hgn
      intro y
      rw [hgi]; exact hx y
    · intro hx y
      rw [← hgi, hx, B0l hgb]
  refine ⟨?_, hker, ?_, ?_⟩
  · intro w
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x₁ x₂ y; simp only [kksForm]; rw [hbr.1, hgb.2.2.1]
    · intro c x y; simp only [kksForm]; rw [hbr.2.1, hgb.2.2.2]
    · intro x y₁ y₂; simp only [kksForm]; rw [hbr.2.2.1, hgb.2.2.1]
    · intro c x y; simp only [kksForm]; rw [hbr.2.2.2.1, hgb.2.2.2]
    · intro x; simp only [kksForm]; rw [hbr.2.2.2.2.1, B0r hgb]
    · intro x y z
      simp only [kksForm]
      rw [← hgb.2.2.1, ← hgb.2.2.1]
      have hj := hbr.2.2.2.2.2 x y z
      have e : br (br x y) z + br (br y z) x + br (br z x) y = 0 := by
        rw [branti hbr (br x y) z, branti hbr (br y z) x, branti hbr (br z x) y]
        rw [← neg_add, ← neg_add, neg_eq_zero]
        rw [← hj]; abel
      rw [e, B0r hgb]
  · intro w h x y hwh
    simp only [kksForm]
    rw [← hgb.2.2.1]
    have hj := hbr.2.2.2.2.2 h x y
    have e : br (br h x) y + br x (br h y) = br h (br x y) := by
      rw [branti hbr (br h x) y, branti hbr h y, brneg_r hbr]
      have : br y (br h x) = - (br h (br x y) + br x (br y h)) := by
        rw [eq_neg_iff_add_eq_zero]; rw [← hj]; abel
      rw [this]; abel
    rw [e, ← hgi, hwh, B0l hgb]
  · rintro ⟨s, hs⟩ w
    by_cases hw : w = 0
    · refine ⟨s, hs, (hker w s).2 ?_⟩
      rw [hw, br0l hbr]
    · exact ⟨w, hw, (hker w w).2 (hbr.2.2.2.2.1 w)⟩

/-- Part 1 of the statement. -/
lemma part1 (Z S : Type) [AddCommGroup Z] [Module ℝ Z] [AddCommGroup S] [Module ℝ S]
      (brS : S → S → S) (hbr : IsLieBracket brS) (hperf : IsPerfectLie brS)
      (ω : (Z × S) → (Z × S) → ℝ)
      (hω : IsCE2Cocycle (fun a b : Z × S => ((0 : Z), brS a.2 b.2)) ω) :
        (∀ (z : Z) (s : S), ω (z, 0) (0, s) = 0 ∧ ω (0, s) (z, 0) = 0) ∧
        (∀ (z₁ z₂ : Z) (s₁ s₂ : S),
          ω (z₁, s₁) (z₂, s₂) = ω (z₁, 0) (z₂, 0) + ω (0, s₁) (0, s₂)) ∧
        (∀ (z : Z) (s : S),
          (z, s) ∈ sympKernel ω ↔
            z ∈ sympKernel (fun a b => ω (a, 0) (b, 0)) ∧
            s ∈ sympKernel (fun a b => ω (0, a) (0, b))) := by
  obtain ⟨hb, halt, hcyc⟩ := hω
  have h0 : ∀ (z : Z) (s : S), ω (0, s) (z, 0) = 0 := by
    intro z s
    obtain ⟨k, x, y, hs⟩ := hperf s
    have hsum : ((0 : Z), s) = ∑ i : Fin k, ((0 : Z), brS (x i) (y i)) := by
      rw [hs]; ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [hsum, Bsuml hb]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have := hcyc ((0 : Z), x i) ((0 : Z), y i) (z, 0)
    simp only [br0l hbr, br0r hbr] at this
    have e : ((0 : Z), (0 : S)) = 0 := rfl
    rw [e, B0l hb, B0l hb] at this
    linarith
  have h1 : ∀ (z : Z) (s : S), ω (z, 0) (0, s) = 0 ∧ ω (0, s) (z, 0) = 0 := by
    intro z s
    refine ⟨?_, h0 z s⟩
    rw [Banti hb halt, h0, neg_zero]
  have h2 : ∀ (z₁ z₂ : Z) (s₁ s₂ : S),
      ω (z₁, s₁) (z₂, s₂) = ω (z₁, 0) (z₂, 0) + ω (0, s₁) (0, s₂) := by
    intro z₁ z₂ s₁ s₂
    have e1 : (z₁, s₁) = (z₁, (0 : S)) + ((0 : Z), s₁) := by ext <;> simp
    have e2 : (z₂, s₂) = (z₂, (0 : S)) + ((0 : Z), s₂) := by ext <;> simp
    rw [e1, e2, hb.1, hb.2.2.1, hb.2.2.1, (h1 z₁ s₂).1, h0 z₂ s₁]
    ring
  refine ⟨h1, h2, ?_⟩
  intro z s
  simp only [sympKernel, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun b => ?_, fun b => ?_⟩
    · have := h (b, 0)
      rw [h2] at this
      have e : ((0 : Z), (0 : S)) = 0 := rfl
      rw [e, B0r hb, add_zero] at this
      exact this
    · have := h (0, b)
      rw [h2] at this
      have e : ((0 : Z), (0 : S)) = 0 := rfl
      rw [e, B0r hb, zero_add] at this
      exact this
  · rintro ⟨hz, hs⟩ ⟨a, b⟩
    rw [h2, hz, hs, add_zero]

end Br

/-! so(3) -/

abbrev V3 := ℝ × ℝ × ℝ

lemma so3_lie : IsLieBracket so3Bracket := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [so3Bracket, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.mk_add_mk, Prod.smul_mk, Prod.mk_eq_zero] <;>
    first
    | (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring)
    | (refine ⟨?_, ?_, ?_⟩ <;> ring)

lemma so3_perf : IsPerfectLie so3Bracket := by
  intro s
  obtain ⟨a, b, c⟩ := s
  refine ⟨3, ![(0, 1, 0), (0, 0, 1), (1, 0, 0)], ![(0, 0, a), (b, 0, 0), (0, c, 0)], ?_⟩
  simp [Fin.sum_univ_three, so3Bracket]

lemma so3_inner : IsAdInvariantInner so3Bracket so3Dot := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intros; simp only [so3Dot, Prod.fst_add, Prod.snd_add]; ring
  · intros; simp only [so3Dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · intros; simp only [so3Dot, Prod.fst_add, Prod.snd_add]; ring
  · intros; simp only [so3Dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · intros; simp only [so3Dot]; ring
  · rintro ⟨x1, x2, x3⟩ h
    have h1 := h (1, 0, 0)
    have h2 := h (0, 1, 0)
    have h3 := h (0, 0, 1)
    simp only [so3Dot] at h1 h2 h3
    simp only [Prod.mk_eq_zero]
    refine ⟨by linarith, by linarith, by linarith⟩
  · intros; simp only [so3Dot, so3Bracket]; ring

lemma decomp (x : V3) : x = x.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + x.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
    x.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  obtain ⟨a, b, c⟩ := x
  simp

lemma cross_zero_iff (w x : V3) (hw : w ≠ 0) :
    so3Bracket w x = 0 ↔ ∃ c : ℝ, x = c • w := by
  obtain ⟨w1, w2, w3⟩ := w
  obtain ⟨x1, x2, x3⟩ := x
  simp only [so3Bracket, Prod.mk_eq_zero, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases a : w1 ≠ 0
    · refine ⟨x1 / w1, ?_, ?_, ?_⟩
      · field_simp
      · field_simp; linear_combination h3
      · field_simp; linear_combination -h2
    by_cases b : w2 ≠ 0
    · refine ⟨x2 / w2, ?_, ?_, ?_⟩
      · field_simp; linear_combination -h3
      · field_simp
      · field_simp; linear_combination h1
    by_cases c : w3 ≠ 0
    · refine ⟨x3 / w3, ?_, ?_, ?_⟩
      · field_simp; linear_combination h2
      · field_simp; linear_combination -h1
      · field_simp
    push_neg at a b c
    exact absurd (by simp [a, b, c]) hw
  · rintro ⟨c, rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, by ring⟩

lemma so3_classify (ω : V3 → V3 → ℝ) :
    IsCE2Cocycle so3Bracket ω ↔ ∃! w : V3, ∀ x y, ω x y = kksForm so3Bracket so3Dot w x y := by
  constructor
  · rintro ⟨hb, halt, -⟩
    set e1 : V3 := (1, 0, 0)
    set e2 : V3 := (0, 1, 0)
    set e3 : V3 := (0, 0, 1)
    have hform : ∀ x y : V3, ω x y = so3Dot (ω e2 e3, ω e3 e1, ω e1 e2) (so3Bracket x y) := by
      intro x y
      conv_lhs => rw [decomp x, decomp y]
      simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, halt]
      rw [Banti hb halt e2 e1, Banti hb halt e3 e2, Banti hb halt e1 e3]
      simp only [so3Dot, so3Bracket]
      ring
    refine ⟨(ω e2 e3, ω e3 e1, ω e1 e2), hform, ?_⟩
    rintro ⟨u1, u2, u3⟩ hu
    have a1 := (hu e2 e3).symm.trans (hform e2 e3)
    have a2 := (hu e3 e1).symm.trans (hform e3 e1)
    have a3 := (hu e1 e2).symm.trans (hform e1 e2)
    simp only [kksForm, so3Dot, so3Bracket, e1, e2, e3] at a1 a2 a3
    simp only [Prod.mk.injEq]
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨w, hw, -⟩
    have : ω = kksForm so3Bracket so3Dot w := funext fun x => funext fun y => hw x y
    rw [this]
    exact (part2 V3 so3Bracket so3Dot so3_lie so3_inner).1 w

/-! tori -/

lemma torus_bil (k : ℕ) : IsBilinear (torusStdForm k) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [torusStdForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl (fun i _ => by ring)

lemma torus_alt (k : ℕ) (u : Fin (2 * k) → ℝ) : torusStdForm k u u = 0 := by
  simp only [torusStdForm]
  exact Finset.sum_eq_zero (fun i _ => by ring)

lemma torus_single_odd (k : ℕ) (u : Fin (2 * k) → ℝ) (i0 : Fin k) :
    torusStdForm k u (Pi.single (⟨2 * i0.1 + 1, by omega⟩ : Fin (2 * k)) 1) =
      u ⟨2 * i0.1, by omega⟩ := by
  unfold torusStdForm
  rw [Finset.sum_eq_single i0]
  · simp [Pi.single_apply, Fin.ext_iff]
  · intro i _ hi
    have : i.1 ≠ i0.1 := fun h => hi (Fin.ext h)
    simp only [Pi.single_apply, Fin.mk.injEq]
    rw [if_neg (by omega), if_neg (by omega)]
    ring
  · intro h; exact absurd (Finset.mem_univ _) h

lemma torus_single_even (k : ℕ) (u : Fin (2 * k) → ℝ) (i0 : Fin k) :
    torusStdForm k u (Pi.single (⟨2 * i0.1, by omega⟩ : Fin (2 * k)) 1) =
      - u ⟨2 * i0.1 + 1, by omega⟩ := by
  unfold torusStdForm
  rw [Finset.sum_eq_single i0]
  · simp [Pi.single_apply, Fin.ext_iff]
  · intro i _ hi
    have : i.1 ≠ i0.1 := fun h => hi (Fin.ext h)
    simp only [Pi.single_apply, Fin.mk.injEq]
    rw [if_neg (by omega), if_neg (by omega)]
    ring
  · intro h; exact absurd (Finset.mem_univ _) h

lemma torus_nondeg (k : ℕ) (u : Fin (2 * k) → ℝ) (hu : u ∈ sympKernel (torusStdForm k)) :
    u = 0 := by
  funext ⟨n, hn⟩
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst hm
    have := hu (Pi.single (⟨2 * m + 1, by omega⟩ : Fin (2 * k)) 1)
    rw [torus_single_odd k u ⟨m, by omega⟩] at this
    exact this
  · subst hm
    have := hu (Pi.single (⟨2 * m, by omega⟩ : Fin (2 * k)) 1)
    rw [torus_single_even k u ⟨m, by omega⟩] at this
    simpa using this

lemma odd_degenerate (k : ℕ) (ω : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) → ℝ)
    (hω : IsCE2Cocycle (fun _ _ : Fin (2 * k + 1) → ℝ => 0) ω) :
    ∃ u : Fin (2 * k + 1) → ℝ, u ≠ 0 ∧ u ∈ sympKernel ω := by
  obtain ⟨hb, halt, -⟩ := hω
  let e : Fin (2 * k + 1) → Fin (2 * k + 1) → ℝ := fun i => Pi.single i 1
  let A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ := Matrix.of fun i j => ω (e i) (e j)
  have hexp : ∀ x y : Fin (2 * k + 1) → ℝ, ω x y = ∑ j, y j * ∑ i, x i * A i j := by
    intro x y
    have dx : x = ∑ i, x i • e i := by
      funext t; simp [e, Pi.single_apply]
    have dy : y = ∑ j, y j • e j := by
      funext t; simp [e, Pi.single_apply]
    rw [dx, dy, Bsuml hb]
    simp only [Bsumr hb, hb.2.1, hb.2.2.2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [A, Matrix.of_apply]
    have hxi : (∑ i, x i • e i) = x := dx.symm
    have hyj : (∑ j, y j • e j) = y := dy.symm
    rw [hxi, hyj]
    ring
  have hskew : A.transpose = -A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    exact Banti hb halt _ _
  have hdet : A.det = 0 := by
    have h1 : A.transpose.det = A.det := Matrix.det_transpose A
    rw [hskew, Matrix.det_neg, Fintype.card_fin, pow_succ, pow_mul] at h1
    norm_num at h1
    linarith
  obtain ⟨v, hv, hvA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  refine ⟨v, hv, fun y => ?_⟩
  rw [hexp]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have := congrFun hvA j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
  rw [this, mul_zero]

end OMA.Sol155086

open OMA.Sol155086 in
theorem OMA.solution : type_of% @OMA.S_mo_155086.main := by
  have P2 := part2 V3 OMA.S_mo_155086.so3Bracket OMA.S_mo_155086.so3Dot so3_lie so3_inner
  refine ⟨fun Z S _ _ _ _ brS hbr hperf ω hω => part1 Z S brS hbr hperf ω hω,
    fun S _ _ br g hbr hg => part2 S br g hbr hg, ?_, ?_⟩
  · refine ⟨⟨so3_lie, so3_perf, so3_inner⟩, so3_classify, ?_, ?_⟩
    · intro w
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl x y
        simp [OMA.S_mo_155086.kksForm, OMA.S_mo_155086.so3Dot]
      · intro hw x
        rw [P2.2.1]
        exact cross_zero_iff w x hw
      · by_cases hw : w = 0
        · refine ⟨((1 : ℝ), (0 : ℝ), (0 : ℝ)), by simp, ?_⟩
          rw [hw]
          intro y
          simp [OMA.S_mo_155086.kksForm, OMA.S_mo_155086.so3Dot]
        · exact ⟨w, hw, (P2.2.1 w w).2 (so3_lie.2.2.2.2.1 w)⟩
    · intro k w hw ωP
      have hK := P2.1 w
      have hT := torus_bil k
      refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · intro x₁ x₂ y
        simp only [ωP, Prod.fst_add, Prod.snd_add]
        rw [hT.1, hK.1.1]; ring
      · intro c x y
        simp only [ωP, Prod.smul_fst, Prod.smul_snd]
        rw [hT.2.1, hK.1.2.1]; ring
      · intro x y₁ y₂
        simp only [ωP, Prod.fst_add, Prod.snd_add]
        rw [hT.2.2.1, hK.1.2.2.1]; ring
      · intro c x y
        simp only [ωP, Prod.smul_fst, Prod.smul_snd]
        rw [hT.2.2.2, hK.1.2.2.2]; ring
      · intro x
        simp only [ωP]
        rw [torus_alt, hK.2.1, add_zero]
      · intro x y z
        simp only [ωP]
        rw [B0l hT, B0l hT, B0l hT]
        have := hK.2.2 x.2 y.2 z.2
        linarith
      · intro z s
        simp only [OMA.S_mo_155086.sympKernel, Set.mem_setOf_eq]
        constructor
        · intro h
          have hz : z ∈ OMA.S_mo_155086.sympKernel (OMA.S_mo_155086.torusStdForm k) := by
            intro a
            have := h (a, 0)
            simp only [ωP] at this
            rwa [B0r hK.1, add_zero] at this
          have hs : s ∈ OMA.S_mo_155086.sympKernel
              (OMA.S_mo_155086.kksForm OMA.S_mo_155086.so3Bracket OMA.S_mo_155086.so3Dot w) := by
            intro b
            have := h (0, b)
            simp only [ωP] at this
            rwa [B0r hT, zero_add] at this
          exact ⟨torus_nondeg k z hz, (cross_zero_iff w s hw).1 ((P2.2.1 w s).1 hs)⟩
        · rintro ⟨rfl, hs⟩ ⟨a, b⟩
          simp only [ωP]
          rw [B0l hT, zero_add]
          exact ((P2.2.1 w s).2 ((cross_zero_iff w s hw).2 hs)) b
  · refine ⟨fun k => ⟨⟨torus_bil k, torus_alt k, ?_⟩, torus_nondeg k⟩, odd_degenerate⟩
    intro x y z
    rw [B0l (torus_bil k), B0l (torus_bil k), B0l (torus_bil k)]
    ring
