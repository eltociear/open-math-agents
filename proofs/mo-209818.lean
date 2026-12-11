import OMAStatements.S_mo_209818

open Polynomial OMA.S_mo_209818

namespace OMA.Sol_mo_209818

theorem mk_mod {K : Type} [Field K] (E : K[X]) (hE : E.Monic) (p : K[X]) :
    AdjoinRoot.mk E (p %ₘ E) = AdjoinRoot.mk E p := by
  rw [← AdjoinRoot.modByMonicHom_mk hE]
  exact AdjoinRoot.mk_leftInverse hE _

theorem mk_rep {K : Type} [Field K] (E : K[X]) (hE : E.Monic) (z : AdjoinRoot E) :
    AdjoinRoot.mk E (representative E z) = z := by
  unfold representative
  rw [mk_mod E hE]
  exact Classical.choose_spec (AdjoinRoot.mk_surjective z)

theorem curve : CurveIdentity := by
  intro K _ E _ hE m f e x j
  unfold encoded representative
  congr 1
  apply modByMonic_eq_of_dvd_sub hE
  rw [← AdjoinRoot.mk_eq_mk, map_pow]
  exact Classical.choose_spec (AdjoinRoot.mk_surjective _)

theorem decoder : Decoder := by
  intro K I _ _ E _ hE m D B A r d a e hcard hinj hd hD hB
  classical
  have hirr : Irreducible E := Fact.out
  have hE1 : E ≠ 1 := fun h => hirr.not_isUnit (h ▸ isUnit_one)
  have hpos : 0 < E.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
  -- interpolation
  let Mx : Matrix A I K := fun x i => (x : K) ^ d i * ∏ j, r x j ^ a i j
  have hker : LinearMap.ker (Matrix.mulVecLin Mx) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hcard)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hint : interpolates A r d a c := by
    intro x hx
    have := congrFun (LinearMap.mem_ker.mp hc) ⟨x, hx⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Mx] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro i _
    ring
  -- nonvanishing of the collapsed polynomial
  have hcol : collapsed E d a e c ≠ 0 := by
    obtain ⟨i0, hi0⟩ : ∃ i0, c i0 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hc0 (funext h)
    intro h0
    have hcoef := congrArg (fun P => P.coeff (powerWeight (a i0) e)) h0
    simp only [collapsed, finset_sum_coeff, coeff_monomial, coeff_zero] at hcoef
    have hmk : AdjoinRoot.mk E (∑ i, if powerWeight (a i) e = powerWeight (a i0) e then
        monomial (d i) (c i) else 0) = 0 := by
      rw [map_sum, ← hcoef]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    rw [AdjoinRoot.mk_eq_zero] at hmk
    have hPdeg : (∑ i, if powerWeight (a i) e = powerWeight (a i0) e then
        monomial (d i) (c i) else (0 : K[X])).natDegree < E.natDegree := by
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := E.natDegree - 1) ?_)
        (by omega)
      intro i _
      split_ifs
      · exact (natDegree_monomial_le _).trans (by have := hd i; omega)
      · simp
    have hP0 := eq_zero_of_dvd_of_natDegree_lt hmk hPdeg
    have := congrArg (fun Q => Q.coeff (d i0)) hP0
    simp only [finset_sum_coeff, coeff_zero] at this
    rw [Finset.sum_eq_single i0] at this
    · simp at this
      exact hi0 this
    · intro i _ hi
      split_ifs with h1
      · rw [coeff_monomial, if_neg]
        intro h2
        exact hi (hinj (Prod.ext h2 h1))
      · simp
    · simp
  have hdeg : (collapsed E d a e c).natDegree ≤ B :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_monomial_le _).trans (hB i))
  -- extraction
  have hext : ∀ z, D < (agreements A r (encoded E e z)).card →
      (collapsed E d a e c).eval z = 0 := by
    intro z hz
    let ρ : Fin m → K[X] := fun j => representative E (z ^ e j)
    have hρ : ∀ j, (ρ j).natDegree ≤ E.natDegree - 1 := fun j => by
      have := natDegree_modByMonic_lt (Classical.choose (AdjoinRoot.mk_surjective (z ^ e j))) hE hE1
      show (representative E (z ^ e j)).natDegree ≤ _
      unfold representative
      omega
    let P : K[X] := ∑ i, C (c i) * X ^ d i * ∏ j, ρ j ^ a i j
    have hPdeg : P.natDegree ≤ D := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      refine natDegree_mul_le.trans ?_
      refine le_trans (add_le_add (natDegree_C_mul_X_pow_le (c i) (d i)) (natDegree_prod_le _ _)) ?_
      refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum (fun j _ => natDegree_pow_le)) _) ?_
      refine le_trans ?_ (hD i)
      apply Nat.add_le_add_left
      unfold powerWeight
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left _ (hρ j)
    have hPev : ∀ x ∈ agreements A r (encoded E e z), P.eval x = 0 := by
      intro x hx
      simp only [agreements, Finset.mem_filter] at hx
      obtain ⟨hxA, hrx⟩ := hx
      rw [← hint x hxA]
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_prod]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [hrx]
      rfl
    have hP0 : P = 0 :=
      eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _ hPev (lt_of_le_of_lt hPdeg hz)
    have hρz : ∀ j, AdjoinRoot.mk E (ρ j) = z ^ e j := fun j => mk_rep E hE _
    have hmk : AdjoinRoot.mk E P = (collapsed E d a e c).eval z := by
      simp only [P, collapsed, map_sum, eval_finsetSum, eval_monomial]
      apply Finset.sum_congr rfl
      intro i _
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, map_prod]
      congr 1
      rw [Finset.prod_congr rfl (fun j _ => by rw [hρz j, ← pow_mul]),
        Finset.prod_pow_eq_pow_sum]
      congr 1
      unfold powerWeight
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [← hmk, hP0, map_zero]
  refine ⟨c, hc0, hint, hcol, hdeg, hext, ?_⟩
  intro Z hZ
  have hsub : Z ⊆ (collapsed E d a e c).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hcol]
    exact hext z (hZ z hz)
  calc Z.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Multiset.toFinset_card_le _
    _ ≤ _ := card_roots' _
    _ ≤ B := hdeg

theorem digits_inj (h : ℕ) (hh : 1 < h) : ∀ (m : ℕ) (u v : Fin m → ℕ), (∀ j, u j < h) →
    (∀ j, v j < h) →
    powerWeight u (digitPowers h m) = powerWeight v (digitPowers h m) → u = v
  | 0, u, v, _, _, _ => funext (fun j => j.elim0)
  | m + 1, u, v, hu, hv, huv => by
    have key : ∀ w : Fin (m + 1) → ℕ, powerWeight w (digitPowers h (m + 1)) =
        w 0 + h * powerWeight (fun x => w x.succ) (digitPowers h m) := by
      intro w
      simp only [powerWeight, digitPowers, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [key u, key v] at huv
    have h0 : u 0 = v 0 := by
      have := congrArg (· % h) huv
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at this
      exact this
    have hrest : powerWeight (fun x => u x.succ) (digitPowers h m) =
        powerWeight (fun x => v x.succ) (digitPowers h m) := by
      rw [h0] at huv
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel huv)
    have := digits_inj h hh m _ _ (fun j => hu _) (fun j => hv _) hrest
    funext j
    exact Fin.cases h0 (fun k => congrFun this k) j

theorem digits_lt (h : ℕ) (hh : 1 < h) : ∀ (m : ℕ) (u : Fin m → ℕ), (∀ j, u j < h) →
    powerWeight u (digitPowers h m) < h ^ m
  | 0, u, _ => by simp [powerWeight]
  | m + 1, u, hu => by
    have ih := digits_lt h hh m (fun x => u x.succ) (fun j => hu _)
    have : powerWeight u (digitPowers h (m + 1)) =
        u 0 + h * powerWeight (fun x => u x.succ) (digitPowers h m) := by
      simp only [powerWeight, digitPowers, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [this, pow_succ]
    have := hu 0
    nlinarith

theorem radix : RadixDecoder := by
  intro K I _ _ E _ hE m D h A r d a hh hcard hinj ha hd hD
  apply decoder K I E hE m D (h ^ m - 1) A r d a (digitPowers h m) hcard ?_ hd hD ?_
  · intro i i' hii
    simp only [Prod.mk.injEq] at hii
    exact hinj (Prod.ext hii.1 (digits_inj h hh m _ _ (ha i) (ha i') hii.2))
  · intro i
    have := digits_lt h hh m (a i) (ha i)
    omega

theorem pw_lin {m : ℕ} (o : Option (Fin m)) (e' : Fin m → ℕ) :
    powerWeight (linearMonomial o) e' = o.elim 0 e' := by
  cases o with
  | none => simp [powerWeight, linearMonomial]
  | some j => simp [powerWeight, linearMonomial]

theorem consec : ConsecutiveDecoder := by
  intro K I _ _ E _ hE m D A r d o hcard hinj hd hD
  apply decoder K I E hE m D m A r d (fun i => linearMonomial (o i)) (consecutivePowers m)
    hcard ?_ hd ?_ ?_
  · intro i i' hii
    simp only [Prod.mk.injEq, pw_lin] at hii
    refine hinj (Prod.ext hii.1 ?_)
    have h2 := hii.2
    show o i = o i'
    rcases h1 : o i with _ | j <;> rcases h1' : o i' with _ | j' <;>
      simp only [h1, h1', Option.elim, consecutivePowers] at h2
    · rfl
    · omega
    · omega
    · rw [Fin.ext (by omega : j.val = j'.val)]
  · intro i
    simp only [pw_lin]
    exact hD i
  · intro i
    simp only [pw_lin]
    rcases h1 : o i with _ | j
    · simp
    · simp only [Option.elim, consecutivePowers]
      exact j.isLt

theorem strict1 : ∃ r : ZMod 7 → Fin 2 → ZMod 7,
    ∀ c : Fin 7 → ZMod 7, interpolates Finset.univ r linearX linearY c → c = 0 := by
  refine ⟨fun x => ![x ^ 3, x ^ 5], fun c hc => ?_⟩
  have h : ∀ x : ZMod 7, c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * x ^ 3 + c 4 * x ^ 4 +
      c 5 * x ^ 5 + c 6 * x ^ 6 = 0 := by
    intro x
    have := hc x (Finset.mem_univ x)
    simp [Fin.sum_univ_seven, Fin.prod_univ_two, linearX, linearY] at this
    linear_combination this
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have e0 : c 0 = 0 := by
    linear_combination (norm := skip) 1 * h0
    ring_nf
    try reduce_mod_char
  have e1 : c 1 = 0 := by
    linear_combination (norm := skip) 6 * h1 + 3 * h2 + 2 * h3 + 5 * h4 + 4 * h5 + 1 * h6
    ring_nf
    try reduce_mod_char
  have e2 : c 2 = 0 := by
    linear_combination (norm := skip) 6 * h1 + 5 * h2 + 3 * h3 + 3 * h4 + 5 * h5 + 6 * h6
    ring_nf
    try reduce_mod_char
  have e3 : c 3 = 0 := by
    linear_combination (norm := skip) 6 * h1 + 6 * h2 + 1 * h3 + 6 * h4 + 1 * h5 + 1 * h6
    ring_nf
    try reduce_mod_char
  have e4 : c 4 = 0 := by
    linear_combination (norm := skip) 6 * h1 + 3 * h2 + 5 * h3 + 5 * h4 + 3 * h5 + 6 * h6
    ring_nf
    try reduce_mod_char
  have e5 : c 5 = 0 := by
    linear_combination (norm := skip) 6 * h1 + 5 * h2 + 4 * h3 + 3 * h4 + 2 * h5 + 1 * h6
    ring_nf
    try reduce_mod_char
  have e6 : c 6 = 0 := by
    linear_combination (norm := skip) 6 * h0 + 6 * h1 + 6 * h2 + 6 * h3 + 6 * h4 + 6 * h5 +
        6 * h6
    ring_nf
    try reduce_mod_char
  funext i
  fin_cases i <;> simp [e0, e1, e2, e3, e4, e5, e6]

theorem strict : StrictGain := by
  refine ⟨strict1, ?_⟩
  intro E _ hE h2 r
  obtain ⟨c, hc0, hint, hcol, hdeg, -, hZ⟩ := decoder (ZMod 7) (Fin 9) E hE 2 2 6 Finset.univ r
    radixX radixY (digitPowers 3 2) (by simp) (by decide) (by rw [h2]; decide)
    (by rw [h2]; decide) (by decide)
  exact ⟨c, hc0, hint, hcol, hdeg, hZ⟩

end OMA.Sol_mo_209818

open OMA.Sol_mo_209818 in
/-- Interpolate by linear algebra (more unknowns than points); a nonzero solution survives
reduction since distinct `(dᵢ, weightᵢ)` with `dᵢ < deg E` give independent coefficients;
agreeing codewords make the univariate composite of degree `≤ D` vanish at `> D` points, so
the residue is a root; the root count bounds the list. The special cases follow, and over
`𝔽₇` the linear support with `y = (x³, x⁵)` is a Vandermonde system. -/
theorem OMA.solution : type_of% @OMA.S_mo_209818.main :=
  ⟨decoder, radix, consec, by unfold ConsecutiveCollision; decide, curve, strict⟩
