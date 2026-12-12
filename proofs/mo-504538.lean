import OMAStatements.S_mo_504538
import Mathlib

namespace OMA.S_mo_504538

section Aux
variable {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R}

lemma invLim_ext {x y : InvLim S} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y
  simp only [InvLim.mk.injEq]
  funext n; exact h n

lemma pi_zero (n : Nat) : S.π n 0 = 0 := (invLimZero S).compat n

lemma sum_val (r : Nat) (f : Fin r → InvLim S) (j : Nat) :
    (invLimSum r f).val j = ∑ i, (f i).val j := by
  induction r with
  | zero => simp [invLimSum, invLimZero]
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    simp only [invLimSum, invLimAdd]
    rw [ih]
    rfl

lemma inKer_iff {j : Nat} {a b : InvLim S} (h : a.val j = b.val j) : InKer j a ↔ InKer j b := by
  unfold InKer proj; rw [h]

lemma ker_mono (x : InvLim S) (m : Nat) : ∀ k, InKer (m + k) x → InKer m x := by
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro h
    apply ih
    unfold InKer proj at h ⊢
    rw [← x.compat (m + k)]
    change S.π (m + k) (x.val (m + k + 1)) = 0
    change x.val (m + k + 1) = 0 at h
    rw [h, pi_zero]

lemma ker_le {x : InvLim S} {a b : Nat} (hab : b ≤ a) (h : InKer a x) : InKer b x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact ker_mono x b k h

lemma cauchy (y : Nat → InvLim S) (hy : ∀ n, InKer n (invLimSub (y (n + 1)) (y n))) :
    ∃ l : InvLim S, ∀ n, InKer n (invLimSub l (y n)) := by
  refine ⟨⟨fun n => (y n).val n, fun n => ?_⟩, fun n => ?_⟩
  · rw [(y (n + 1)).compat n]
    have := hy n
    unfold InKer proj invLimSub invLimAdd invLimNeg at this
    exact add_neg_eq_zero.mp this
  · show (y n).val n + -(y n).val n = 0
    exact add_neg_cancel _

lemma gen (n r : Nat) (g : Fin r → InvLim S) (hg : StepwiseGen n r g) (x : InvLim S)
    (hx : InKer n x) : ∃ c : Fin r → InvLim S, x = invLimSum r (fun i => invLimMul (c i) (g i)) := by
  obtain ⟨_, h2, h3⟩ := hg
  let P : Nat → (Fin r → InvLim S) → Prop := fun m D =>
    InKer (n + m + 1) (invLimSub x (invLimSum r (fun i => invLimMul (D i) (g i))))
  have hstep : ∀ m (D : Fin r → InvLim S), P m D → ∃ d : Fin r → InvLim S,
      (∀ i, InKer m (d i)) ∧ P (m + 1) (fun i => invLimAdd (D i) (d i)) := by
    intro m D hD
    obtain ⟨d, hd1, hd2⟩ := h3 m _ hD
    refine ⟨d, hd1, ?_⟩
    show InKer (n + m + 2) _
    refine (inKer_iff ?_).mpr hd2
    simp only [invLimSub, invLimAdd, invLimNeg, invLimMul, sum_val, add_mul,
      Finset.sum_add_distrib]
    ring
  obtain ⟨D0, hD0⟩ := h2 x hx
  let seq : (m : Nat) → {D : Fin r → InvLim S // P m D} := fun m =>
    Nat.rec (motive := fun m => {D : Fin r → InvLim S // P m D}) ⟨D0, hD0⟩
      (fun m s => ⟨fun i => invLimAdd (s.1 i) (Classical.choose (hstep m s.1 s.2) i),
        (Classical.choose_spec (hstep m s.1 s.2)).2⟩) m
  have hseq : ∀ m i, InKer m (invLimSub ((seq (m + 1)).1 i) ((seq m).1 i)) := by
    intro m i
    have hd := (Classical.choose_spec (hstep m (seq m).1 (seq m).2)).1 i
    refine (inKer_iff ?_).mpr hd
    show ((seq m).1 i).val m + _ + -((seq m).1 i).val m = _
    ring
  choose c hc using fun i => cauchy (fun m => (seq m).1 i) (fun m => hseq m i)
  refine ⟨c, invLim_ext fun j => ?_⟩
  have h1 : InKer j (invLimSub x (invLimSum r (fun i => invLimMul ((seq j).1 i) (g i)))) :=
    ker_le (by omega) (seq j).2
  unfold InKer proj at h1
  simp only [invLimSub, invLimAdd, invLimNeg, sum_val, invLimMul] at h1
  rw [sum_val]
  have hc' : ∀ i, (c i).val j = ((seq j).1 i).val j := fun i => by
    have := hc i j
    unfold InKer proj invLimSub invLimAdd invLimNeg at this
    exact add_neg_eq_zero.mp this
  simp only [invLimMul, hc']
  exact add_neg_eq_zero.mp h1

end Aux

lemma lift : ∀ (n : Nat) (R : Nat → Type) [∀ n, CommRing (R n)] (S : InvRingSys R),
    AllSurj S → ∀ a : R n, ∃ x : InvLim S, proj n x = a := by
  intro n
  induction n with
  | zero =>
    intro R _ S hS a
    let u : (k : Nat) → R k := fun k =>
      Nat.rec (motive := fun k => R k) a (fun k b => Classical.choose (hS k b)) k
    exact ⟨⟨u, fun k => Classical.choose_spec (hS k (u k))⟩, rfl⟩
  | succ n ih =>
    intro R _ S hS a
    let S' : InvRingSys (fun k => R (k + 1)) :=
      { π := fun k => S.π (k + 1)
        π_one := fun k => S.π_one (k + 1)
        π_add := fun k => S.π_add (k + 1)
        π_mul := fun k => S.π_mul (k + 1) }
    obtain ⟨x', hx'⟩ := ih (fun k => R (k + 1)) S' (fun k b => hS (k + 1) b) a
    refine ⟨⟨fun k => match k with
      | 0 => S.π 0 (x'.val 0)
      | k + 1 => x'.val k, fun k => ?_⟩, hx'⟩
    cases k with
    | zero => rfl
    | succ k => exact x'.compat k

theorem part1 : Part1 := by
  intro Obj H0 H1 _ CS P hP
  have h1 : ∀ n F, HasFiltration CS P n F → ∀ x : H1 F, x = 0 := by
    intro n F hF
    induction hF with
    | zero hPF => exact hP _ hPF
    | succ hses hPK _ ih => exact CS.h1_exact hses (hP _ hPK) ih
  exact ⟨h1, fun n K E Q h hK q => CS.h0_surj_of_h1_zero h (h1 n K hK) q⟩

theorem part2 : Part2 := by
  intro R _ S hS
  refine ⟨fun n a => lift n R S hS a, fun x hx => invLim_ext fun n => hx n, ?_⟩
  intro y hy
  obtain ⟨l, hl⟩ := cauchy y hy
  refine ⟨l, hl, fun l' hl' => invLim_ext fun n => ?_⟩
  have a1 := hl n
  have a2 := hl' n
  unfold InKer proj invLimSub invLimAdd invLimNeg at a1 a2
  rw [add_neg_eq_zero.mp a1, add_neg_eq_zero.mp a2]

theorem part3 : Part3 := by
  intro R _ S
  have hpow : GradedKerMul S → ∀ k (t : InvLim S), InKer 0 t → InKer k (invLimPow t (k + 1)) := by
    intro hG k t ht
    induction k with
    | zero =>
      unfold InKer proj at ht ⊢
      show 1 * t.val 0 = 0
      rw [ht, mul_zero]
    | succ k ih =>
      have := hG k t (invLimPow t (k + 1)) ht ih
      refine (inKer_iff ?_).mp this
      show t.val (k + 1) * _ = _ * t.val (k + 1)
      ring
  refine ⟨hpow, fun n r g hg x hx => gen n r g hg x hx, ?_⟩
  intro hG n t ht h2 h3 x
  have hT := hpow hG n t ht
  constructor
  · intro hx
    have hsg : StepwiseGen n 1 (fun _ => invLimPow t (n + 1)) := by
      refine ⟨fun _ => hT, fun z hz => ?_, fun m z hz => ?_⟩
      · obtain ⟨d, hd⟩ := h2 z hz
        refine ⟨fun _ => d, (inKer_iff ?_).mpr hd⟩
        simp [invLimSub, invLimAdd, invLimNeg, sum_val, invLimMul]
      · obtain ⟨d, hd1, hd2⟩ := h3 m z hz
        refine ⟨fun _ => d, fun _ => hd1, (inKer_iff ?_).mpr hd2⟩
        simp [invLimSub, invLimAdd, invLimNeg, sum_val, invLimMul]
    obtain ⟨c, hc⟩ := gen n 1 _ hsg x hx
    refine ⟨c 0, invLim_ext fun j => ?_⟩
    rw [hc, sum_val]
    simp [invLimMul]
  · rintro ⟨c, rfl⟩
    unfold InKer proj at hT ⊢
    show c.val n * (invLimPow t (n + 1)).val n = 0
    rw [hT, mul_zero]

theorem part4 : Part4 := by
  intro R _ S hS hsq u
  let πh : ∀ n, R (n + 1) →+* R n := fun n =>
    { toFun := S.π n, map_one' := S.π_one n, map_mul' := S.π_mul n,
      map_zero' := pi_zero n, map_add' := S.π_add n }
  have hπ : ∀ n a, πh n a = S.π n a := fun _ _ => rfl
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v.val 0, ?_⟩
    have := congrArg (fun z : InvLim S => z.val 0) hv
    exact this
  · rintro ⟨v0, hv0⟩
    have hunit : ∀ m, IsUnit (u.val m) := by
      intro m
      induction m with
      | zero => exact isUnit_iff_exists_inv.mpr ⟨v0, hv0⟩
      | succ m ih =>
        obtain ⟨w, hw⟩ := hS m (ih.unit⁻¹ : (R m)ˣ)
        have he : S.π m (u.val (m + 1) * w - 1) = 0 := by
          rw [← hπ, map_sub, map_mul, map_one, hπ, hπ, u.compat, hw]
          simp
        have he2 := hsq m _ _ he he
        refine isUnit_iff_exists_inv.mpr ⟨w * (1 - (u.val (m + 1) * w - 1)), ?_⟩
        linear_combination -he2
    refine ⟨⟨fun m => ((hunit m).unit⁻¹ : (R m)ˣ), fun m => ?_⟩, ?_⟩
    · have h1 : u.val m * S.π m (((hunit (m + 1)).unit⁻¹ : (R (m + 1))ˣ) : R (m + 1)) = 1 := by
        rw [← u.compat m, ← hπ, ← hπ, ← map_mul]
        simp
      have h2 : u.val m * (((hunit m).unit⁻¹ : (R m)ˣ) : R m) = 1 := by simp
      calc S.π m (((hunit (m + 1)).unit⁻¹ : (R (m + 1))ˣ) : R (m + 1))
          = ((hunit m).unit⁻¹ : (R m)ˣ) * (u.val m * S.π m _) := by
            rw [← mul_assoc, mul_comm _ (u.val m), h2, one_mul]
        _ = _ := by rw [h1, mul_one]
    · refine invLim_ext fun m => ?_
      show u.val m * _ = 1
      simp

end OMA.S_mo_504538

theorem OMA.solution : type_of% @OMA.S_mo_504538.main :=
  ⟨OMA.S_mo_504538.part1, OMA.S_mo_504538.part2, OMA.S_mo_504538.part3, OMA.S_mo_504538.part4⟩
