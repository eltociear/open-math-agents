import OMAStatements.S_mo_250782
import Mathlib

namespace OMA.P250782
open OMA.S_mo_250782 Polynomial

lemma conc2 : (chowAdd (segreCompleteInt 3 [1, 1]) (segreCompleteInt 3 [1, 1])) ≠
    segreCompleteInt 3 [1, 2] := by
  intro h
  have := congrFun h ⟨3, by decide⟩
  revert this; decide +kernel

lemma conc3a :
    segreHypersurface 2 2 ≠ naiveIE (segreHypersurface 2 1) (segreHypersurface 2 1)
        (segreCompleteInt 2 [1, 1]) ∧
     segreHypersurface 2 2 ⟨2, by decide⟩ = -4 ∧
     naiveIE (segreHypersurface 2 1) (segreHypersurface 2 1) (segreCompleteInt 2 [1, 1])
       ⟨2, by decide⟩ = -3 ∧
     blResidualSegre 2 2 (blSmul 2 (strictLineSegre 2)) = segreHypersurface 2 2 := by
  refine ⟨fun h => ?_, by decide +kernel, by decide +kernel, ?_⟩
  · have := congrFun h ⟨2, by decide⟩
    revert this; decide +kernel
  · funext k; fin_cases k <;> decide +kernel

lemma conc4 :
    let sCoplanar := segreCompleteInt 3 [1, 3]
    let sNonCoplanar := blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3))
    sCoplanar ≠ sNonCoplanar ∧
     sCoplanar ⟨2, by decide⟩ = 3 ∧ sCoplanar ⟨3, by decide⟩ = -12 ∧
     sNonCoplanar ⟨2, by decide⟩ = 3 ∧ sNonCoplanar ⟨3, by decide⟩ = -10 ∧
     virtualEuler sCoplanar = 0 ∧ virtualEuler sNonCoplanar = 2 := by
  intro sC sN
  refine ⟨fun h => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  have := congrFun h ⟨3, by decide⟩
  revert this; decide +kernel

lemma conc8 :
    let sL2 := segreHypersurface 2 1
    let sPt2 := segreCompleteInt 2 [1, 1]
    let csm2 := naiveIE (fultonClass sL2) (fultonClass sL2) (fultonClass sPt2)
    let cF2 := fultonClass (segreHypersurface 2 2)
    csm2 ⟨2, by decide⟩ = 3 ∧
     cF2 ⟨2, by decide⟩ = 2 ∧
     chowSub csm2 cF2 = sPt2 := by
  intro sL2 sPt2 csm2 cF2
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  funext k; fin_cases k <;> decide +kernel


/-! ## General machinery: `ChowClass n ↪ ℤ[X] ⧸ (X^(n+1))` -/

lemma foldl_add {m : ℕ} (f : Fin m → ℤ) :
    ∀ (l : List (Fin m)) (a : ℤ), l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by
      rw [List.foldl_cons, foldl_add f l, List.map_cons, List.sum_cons]; ring

lemma finSumInt_eq {m : ℕ} (f : Fin m → ℤ) : finSumInt f = ∑ i, f i := by
  rw [finSumInt, foldl_add, zero_add, Fin.sum_univ_def]

section Q
variable {n : ℕ}

abbrev QR (n : ℕ) := ℤ[X] ⧸ Ideal.span {(X : ℤ[X]) ^ (n + 1)}

noncomputable def mkQ (n : ℕ) : ℤ[X] →+* QR n := Ideal.Quotient.mk _

noncomputable def P (α : ChowClass n) : ℤ[X] := ∑ i : Fin (n + 1), C (α i) * X ^ (i : ℕ)

noncomputable def ψ (α : ChowClass n) : QR n := mkQ n (P α)

lemma coeff_P (α : ChowClass n) (k : ℕ) (hk : k < n + 1) : (P α).coeff k = α ⟨k, hk⟩ := by
  unfold P
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; ext; exact h.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mk_eq_iff (p q : ℤ[X]) : mkQ n p = mkQ n q ↔ ∀ d < n + 1, p.coeff d = q.coeff d := by
  unfold mkQ
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero]

lemma ψ_eq_mk (α : ChowClass n) (p : ℤ[X]) :
    ψ α = mkQ n p ↔ ∀ d (hd : d < n + 1), α ⟨d, hd⟩ = p.coeff d := by
  unfold ψ; rw [mk_eq_iff]
  constructor
  · intro h d hd; rw [← coeff_P α d hd]; exact h d hd
  · intro h d hd; rw [coeff_P α d hd]; exact h d hd

lemma ψ_inj {α β : ChowClass n} (h : ψ α = ψ β) : α = β := by
  funext i
  have := (mk_eq_iff _ _).1 h i i.2
  rwa [coeff_P α i i.2, coeff_P β i i.2] at this

lemma ψ_mul (α β : ChowClass n) : ψ (chowMul α β) = ψ α * ψ β := by
  have : ψ α * ψ β = mkQ n (P α * P β) := by unfold ψ; rw [map_mul]
  rw [this, ψ_eq_mk]
  intro d hd
  unfold chowMul
  rw [finSumInt_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj := j.2
  rw [coeff_P α j (by omega), coeff_P β (d - j) (by omega)]

lemma ψ_add (α β : ChowClass n) : ψ (chowAdd α β) = ψ α + ψ β := by
  have : ψ α + ψ β = mkQ n (P α + P β) := by unfold ψ; rw [map_add]
  rw [this, ψ_eq_mk]
  intro d hd
  rw [coeff_add, coeff_P α d hd, coeff_P β d hd]; rfl

lemma ψ_sub (α β : ChowClass n) : ψ (chowSub α β) = ψ α - ψ β := by
  have : ψ α - ψ β = mkQ n (P α - P β) := by unfold ψ; rw [map_sub]
  rw [this, ψ_eq_mk]
  intro d hd
  rw [coeff_sub, coeff_P α d hd, coeff_P β d hd]; rfl

lemma mkQ_C (c : ℤ) : mkQ n (C c) = (c : QR n) := eq_intCast ((mkQ n).comp C) c

lemma ψ_smul (c : ℤ) (α : ChowClass n) : ψ (chowSmul c α) = (c : QR n) * ψ α := by
  have : (c : QR n) * ψ α = mkQ n (C c * P α) := by unfold ψ; rw [map_mul, mkQ_C]
  rw [this, ψ_eq_mk]
  intro d hd
  rw [coeff_C_mul, coeff_P α d hd]; rfl

lemma ψ_one : ψ (chowOne n) = 1 := by
  rw [show (1 : QR n) = mkQ n 1 from (map_one _).symm, ψ_eq_mk]
  intro d hd
  simp only [chowOne, coeff_one]

lemma ψ_zero : ψ (chowZero n) = 0 := by
  rw [show (0 : QR n) = mkQ n 0 from (map_zero _).symm, ψ_eq_mk]
  intro d hd; simp [chowZero]

noncomputable def xQ (n : ℕ) : QR n := mkQ n X

lemma ψ_H : ψ (chowH n) = xQ n := by
  unfold xQ; rw [ψ_eq_mk]
  intro d hd
  simp only [chowH, coeff_X]
  by_cases h : d = 1
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma xQ_pow : xQ n ^ (n + 1) = 0 := by
  unfold xQ mkQ
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

lemma ψ_pow (α : ChowClass n) : ∀ k, ψ (chowPow α k) = ψ α ^ k
  | 0 => by rw [chowPow, ψ_one, pow_zero]
  | k + 1 => by rw [chowPow, ψ_mul, ψ_pow α k]; exact (pow_succ' _ _).symm

lemma P_vsum {M : ℕ} (c : Fin M → ℤ) (v : Fin M → ChowClass n) :
    P (n := n) (fun k => finSumInt (fun j => c j * v j k)) = ∑ j, C (c j) * P (v j) := by
  unfold P
  simp only [finSumInt_eq, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

lemma ψ_vsum {M : ℕ} (c : Fin M → ℤ) (v : Fin M → ChowClass n) :
    ψ (n := n) (fun k => finSumInt (fun j => c j * v j k)) = ∑ j, (c j : QR n) * ψ (v j) := by
  unfold ψ; rw [P_vsum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, mkQ_C]

lemma ψ_unitInv (α : ChowClass n) :
    ψ (chowUnitInv α) = ∑ j : Fin (n + 1), (1 - ψ α) ^ (j : ℕ) := by
  have : chowUnitInv α = fun k => finSumInt (fun j : Fin (n + 1) =>
      (1 : ℤ) * chowPow (chowSub (chowOne n) α) j.1 k) := by
    funext k; simp only [chowUnitInv, one_mul]
  rw [this, ψ_vsum]
  simp only [Int.cast_one, one_mul, ψ_pow, ψ_sub, ψ_one]

noncomputable def ιQ (n : ℕ) (d : ℤ) : QR n := ψ (chowLinearInv n d)

lemma ψ_lin (d : ℤ) : ψ (chowAdd (chowOne n) (chowSmul d (chowH n))) = 1 + d * xQ n := by
  rw [ψ_add, ψ_one, ψ_smul, ψ_H]

lemma ι_spec (d : ℤ) : (1 + d * xQ n) * ιQ n d = 1 := by
  unfold ιQ chowLinearInv
  rw [ψ_unitInv, ψ_lin, Fin.sum_univ_eq_sum_range (fun j => (1 - (1 + (d : QR n) * xQ n)) ^ j)]
  have := geom_sum_mul_neg (1 - (1 + (d : QR n) * xQ n)) (n + 1)
  rw [mul_comm]
  have hz : (1 - (1 + (d : QR n) * xQ n)) ^ (n + 1) = 0 := by
    rw [show 1 - (1 + (d : QR n) * xQ n) = -(d : QR n) * xQ n by ring, mul_pow, xQ_pow, mul_zero]
  rw [hz, sub_zero, show 1 - (1 - (1 + (d : QR n) * xQ n)) = 1 + (d : QR n) * xQ n by ring]
    at this
  exact this

lemma ψ_segH (d : ℤ) : ψ (segreHypersurface n d) = d * xQ n * ιQ n d := by
  unfold segreHypersurface; rw [ψ_mul, ψ_smul, ψ_H]; rfl

lemma ψ_segCI : ∀ ds : List ℤ, ψ (segreCompleteInt n ds) =
    (ds.map fun d : ℤ => ((d : ℤ) : QR n) * xQ n * ιQ n d).prod
  | [] => by rw [segreCompleteInt, ψ_one]; rfl
  | d :: ds => by rw [segreCompleteInt, ψ_mul, ψ_segH, ψ_segCI ds, List.map_cons, List.prod_cons]

lemma ψ_tangent : ψ (chowTangent n) = (1 + xQ n) ^ (n + 1) := by
  unfold chowTangent; rw [ψ_pow, ψ_add, ψ_one, ψ_H]

noncomputable def uQ (n : ℕ) (d : ℤ) : QR n := xQ n * ιQ n d

lemma uQ_pow (d : ℤ) : uQ n d ^ (n + 1) = 0 := by
  unfold uQ; rw [mul_pow, xQ_pow, zero_mul]

noncomputable def T (n : ℕ) (d : ℤ) : QR n →+* QR n :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom (Int.castRingHom _) (uQ n d)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [uQ_pow])

lemma T_mk (d : ℤ) (p : ℤ[X]) : T n d (mkQ n p) = p.eval₂ (Int.castRingHom _) (uQ n d) := rfl

lemma T_x (d : ℤ) : T n d (xQ n) = uQ n d := by
  unfold xQ; rw [T_mk]; simp

lemma ψ_twist (d : ℤ) (α : ChowClass n) : ψ (chowTwist n d α) = T n d (ψ α) := by
  have h1 : chowTwist n d α = fun k => finSumInt (fun j : Fin (n + 1) =>
      α j * chowPow (chowMul (chowH n) (chowLinearInv n d)) j.1 k) := rfl
  rw [h1, ψ_vsum (fun j => α j)
    (fun j : Fin (n + 1) => chowPow (chowMul (chowH n) (chowLinearInv n d)) j.1)]
  unfold ψ; rw [T_mk]
  unfold P
  rw [eval₂_finset_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [eval₂_mul, eval₂_C, eval₂_X_pow]
  change _ * ψ _ = _
  rw [ψ_pow, ψ_mul, ψ_H]
  rfl

lemma T_ext {f g : QR n →+* QR n} (h : f (xQ n) = g (xQ n)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a; simp
  · exact h

lemma ι_zero : ιQ n 0 = 1 := by
  have := ι_spec (n := n) 0
  simpa using this

lemma T_zero : T n 0 = RingHom.id _ := by
  apply T_ext; rw [T_x]; unfold uQ; rw [ι_zero, mul_one]; rfl

lemma T_ι (d e : ℤ) : (1 + d * uQ n e) * T n e (ιQ n d) = 1 := by
  have := congrArg (T n e) (ι_spec (n := n) d)
  rw [map_mul, map_add, map_one, map_mul, map_intCast, T_x] at this
  exact this

lemma T_comp (d1 d2 : ℤ) : (T n d2).comp (T n d1) = T n (d1 + d2) := by
  apply T_ext
  rw [RingHom.comp_apply, T_x, T_x]
  unfold uQ
  rw [map_mul, T_x]
  unfold uQ
  have h2 := ι_spec (n := n) d2
  have hs := ι_spec (n := n) (d1 + d2)
  have hT := T_ι (n := n) d1 d2
  unfold uQ at hT
  push_cast at hs
  set x := xQ n
  set ι2 := ιQ n d2
  set ιs := ιQ n (d1 + d2)
  set t := T n d2 (ιQ n d1)
  linear_combination (-x * ι2 * t) * hs + (x * ιs * t) * h2 + (x * ιs) * hT

lemma aluffi (d1 d2 : ℤ) : segreHypersurface n (d1 + d2) =
    aluffiResidual n d1 (segreHypersurface n d2) := by
  apply ψ_inj
  unfold aluffiResidual
  rw [ψ_add, ψ_mul, ψ_twist, ψ_segH, ψ_segH, ψ_segH]
  rw [map_mul, map_mul, map_intCast, T_x]
  have h1 := ι_spec (n := n) d1
  have hs := ι_spec (n := n) (d1 + d2)
  have hT := T_ι (n := n) d2 d1
  unfold uQ at hT ⊢
  push_cast at hs ⊢
  change _ = _ + ιQ n d1 * _
  set x := xQ n
  set ι1 := ιQ n d1
  set ιs := ιQ n (d1 + d2)
  set t := T n d1 (ιQ n d2)
  linear_combination (-((d1 : QR n) + d2) * x * ιs - d2 * x * ι1 * ιs * t) * h1 +
    (d1 * x * ι1 + d2 * x * ι1 ^ 2 * t) * hs + (-(d2 : QR n) * x * ι1 * ιs) * hT

end Q

/-! ## Part (1), (2), (6) -/

lemma part1 (n : ℕ) (α β γ : ChowClass n) (d d1 d2 : ℤ) :
      chowMul α β = chowMul β α ∧
      chowMul (chowMul α β) γ = chowMul α (chowMul β γ) ∧
      chowMul (chowOne n) α = α ∧
      chowMul (chowAdd (chowOne n) (chowSmul d (chowH n))) (chowLinearInv n d) = chowOne n ∧
      chowTwist n 0 α = α ∧
      chowTwist n d2 (chowTwist n d1 α) = chowTwist n (d1 + d2) α ∧
      chowTwist n d (chowMul α β) = chowMul (chowTwist n d α) (chowTwist n d β) := by
  refine ⟨ψ_inj ?_, ψ_inj ?_, ψ_inj ?_, ψ_inj ?_, ψ_inj ?_, ψ_inj ?_, ψ_inj ?_⟩
  · rw [ψ_mul, ψ_mul, mul_comm]
  · rw [ψ_mul, ψ_mul, ψ_mul, ψ_mul, mul_assoc]
  · rw [ψ_mul, ψ_one, one_mul]
  · rw [ψ_mul, ψ_lin, ψ_one]; exact ι_spec d
  · rw [ψ_twist, T_zero]; rfl
  · rw [ψ_twist, ψ_twist, ψ_twist, ← T_comp]; rfl
  · rw [ψ_twist, ψ_mul, ψ_mul, ψ_twist, ψ_twist, map_mul]

lemma part6 (n : ℕ) (ds1 ds2 : List ℤ) :
      segreCompleteInt n (ds1 ++ ds2) = chowMul (segreCompleteInt n ds1) (segreCompleteInt n ds2) ∧
      chowMul (fultonClass (segreCompleteInt n ds1)) (fultonClass (segreCompleteInt n ds2)) =
        chowMul (chowTangent n) (fultonClass (segreCompleteInt n (ds1 ++ ds2))) := by
  constructor
  · apply ψ_inj; rw [ψ_mul, ψ_segCI, ψ_segCI, ψ_segCI, List.map_append, List.prod_append]
  · apply ψ_inj
    simp only [fultonClass, ψ_mul, ψ_segCI, List.map_append, List.prod_append]
    ring

/-! ## Part (3b) -/

lemma red_le (n : ℕ) (h : 2 ≤ n) :
    Ideal.span {(X : ℤ[X]) ^ (n + 1)} ≤ Ideal.span {(X : ℤ[X]) ^ (2 + 1)} := by
  rw [Ideal.span_singleton_le_span_singleton]; exact pow_dvd_pow _ (by omega)

noncomputable def red (n : ℕ) (h : 2 ≤ n) : QR n →+* QR 2 := Ideal.Quotient.factor (red_le n h)

lemma red_mk (n : ℕ) (h : 2 ≤ n) (p : ℤ[X]) : red n h (mkQ n p) = mkQ 2 p := rfl

lemma red_x (n : ℕ) (h : 2 ≤ n) : red n h (xQ n) = xQ 2 := rfl

lemma red_ι (n : ℕ) (h : 2 ≤ n) (d : ℤ) : (1 + (d : QR 2) * xQ 2) * red n h (ιQ n d) = 1 := by
  have := congrArg (red n h) (ι_spec (n := n) d)
  rw [map_mul, map_add, map_one, map_mul, map_intCast, red_x] at this
  exact this

lemma ι2_eq (d : ℤ) (y : QR 2) (h : (1 + (d : QR 2) * xQ 2) * y = 1) :
    y = 1 - (d : QR 2) * xQ 2 + (d : QR 2) ^ 2 * xQ 2 ^ 2 := by
  have hx := xQ_pow (n := 2)
  linear_combination (1 - (d : QR 2) * xQ 2 + (d : QR 2) ^ 2 * xQ 2 ^ 2) * h +
    (-(d : QR 2) ^ 3 * y) * hx

lemma coeff2_of_red (n : ℕ) (hn : 2 ≤ n) (α : ChowClass n) (c : ℤ)
    (h : red n hn (ψ α) = (c : QR 2) * xQ 2 ^ 2) : α ⟨2, by omega⟩ = c := by
  have h2 : mkQ 2 (P α) = mkQ 2 (C c * X ^ 2) := by
    rw [map_mul, mkQ_C, map_pow]; exact h
  have h3 := (mk_eq_iff (n := 2) _ _).1 h2 2 (by norm_num)
  rw [coeff_P _ 2 (by omega), coeff_C_mul_X_pow] at h3
  simpa using h3

lemma part3b (n : ℕ) (hn : 2 ≤ n) (d1 d2 : ℤ) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
      segreHypersurface n (d1 + d2) ⟨2, Nat.lt_succ_of_le hn⟩ -
      naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2])
        ⟨2, Nat.lt_succ_of_le hn⟩ = -(d1 * d2) ∧
      segreHypersurface n (d1 + d2) ≠
      naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2]) := by
  have key : chowSub (segreHypersurface n (d1 + d2)) (naiveIE (segreHypersurface n d1)
      (segreHypersurface n d2) (segreCompleteInt n [d1, d2])) ⟨2, by omega⟩ = -(d1 * d2) := by
    apply coeff2_of_red n hn
    unfold naiveIE
    rw [ψ_sub, ψ_sub, ψ_add, ψ_segCI, ψ_segH, ψ_segH, ψ_segH]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_sub, map_add,
      map_mul, map_one, map_intCast, red_x]
    rw [ι2_eq _ _ (red_ι n hn d1), ι2_eq _ _ (red_ι n hn d2), ι2_eq _ _ (red_ι n hn (d1 + d2))]
    have hx := xQ_pow (n := 2)
    push_cast
    set a : QR 2 := (d1 : QR 2)
    set b : QR 2 := (d2 : QR 2)
    set x := xQ 2
    linear_combination (a * b * (a ^ 2 * b ^ 2 * x ^ 3 - a ^ 2 * b * x ^ 2 + a ^ 2 * x -
      a * b ^ 2 * x ^ 2 + a * b * x + 2 * a + b ^ 2 * x + 2 * b)) * hx
  refine ⟨key, fun heq => ?_⟩
  have k2 := key
  unfold chowSub at k2
  rw [heq, sub_self] at k2
  exact mul_ne_zero h1 h2 (neg_eq_zero.1 k2.symm)

/-! ## Part (7): blow-up ring -/

section Bl
variable {n : ℕ}

noncomputable def Q (α : BlChowClass n) : ℤ[X] :=
  C (α.hPart ⟨0, Nat.zero_lt_succ n⟩) + ∑ j : Fin n, C (α.ePart j) * X ^ ((j : ℕ) + 1)

noncomputable def φ (α : BlChowClass n) : QR n := mkQ n (Q α)

lemma coeffQ0 (α : BlChowClass n) : (Q α).coeff 0 = α.hPart ⟨0, Nat.zero_lt_succ n⟩ := by
  unfold Q
  rw [coeff_add, coeff_C_zero, finset_sum_coeff, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [coeff_C_mul_X_pow, if_neg (by omega : ¬ (0 = (j : ℕ) + 1))]

lemma coeffQs (α : BlChowClass n) (k : ℕ) (hk : k < n) :
    (Q α).coeff (k + 1) = α.ePart ⟨k, hk⟩ := by
  unfold Q
  rw [coeff_add, coeff_C, if_neg (by omega : ¬ (k + 1 = 0)), zero_add, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; ext; simp only []; omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma chowMul0 (a b : ChowClass n) : chowMul a b ⟨0, Nat.zero_lt_succ n⟩ =
    a ⟨0, Nat.zero_lt_succ n⟩ * b ⟨0, Nat.zero_lt_succ n⟩ := by
  have h : mkQ n (P (chowMul a b)) = mkQ n (P a * P b) := by rw [map_mul]; exact ψ_mul a b
  have := (mk_eq_iff _ _).1 h 0 (Nat.zero_lt_succ n)
  rwa [coeff_P _ 0 (Nat.zero_lt_succ n), mul_coeff_zero, coeff_P _ 0 (Nat.zero_lt_succ n),
    coeff_P _ 0 (Nat.zero_lt_succ n)] at this

lemma φ_mul (α β : BlChowClass n) : φ (blMul α β) = φ α * φ β := by
  have : φ α * φ β = mkQ n (Q α * Q β) := by unfold φ; rw [map_mul]
  rw [this]; unfold φ; rw [mk_eq_iff]
  intro d hd
  rcases d with _ | j
  · rw [coeffQ0, mul_coeff_zero, coeffQ0, coeffQ0]; exact chowMul0 _ _
  · have hj : j < n := by omega
    rw [coeffQs _ j hj, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (Q α).coeff a * (Q β).coeff b),
      Finset.sum_range_succ, Finset.sum_range_succ']
    beta_reduce
    rw [Nat.sub_zero, Nat.sub_self, coeffQ0, coeffQ0, coeffQs α j hj, coeffQs β j hj,
      Finset.sum_range (fun k => (Q α).coeff (k + 1) * (Q β).coeff (j + 1 - (k + 1)))]
    have hmid : ∑ i : Fin j, (Q α).coeff ((i : ℕ) + 1) * (Q β).coeff (j + 1 - ((i : ℕ) + 1)) =
        finSumInt (m := j) (fun i =>
          α.ePart ⟨i.1, Nat.lt_trans i.2 hj⟩ * β.ePart ⟨j - 1 - i.1, by omega⟩) := by
      rw [finSumInt_eq]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi := i.2
      rw [coeffQs α i (by omega), show j + 1 - ((i : ℕ) + 1) = (j - 1 - i) + 1 by omega,
        coeffQs β _ (by omega)]
    rw [hmid]
    show _ = _
    change α.hPart _ * β.ePart _ + α.ePart _ * β.hPart _ + finSumInt _ = _
    ring

lemma φ_add (α β : BlChowClass n) : φ (blAdd α β) = φ α + φ β := by
  unfold φ; rw [← map_add]; congr 1
  simp only [Q, blAdd, chowAdd, map_add, add_mul, Finset.sum_add_distrib]; ring

lemma φ_sub (α β : BlChowClass n) : φ (blSub α β) = φ α - φ β := by
  unfold φ; rw [← map_sub]; congr 1
  simp only [Q, blSub, chowSub, map_sub, sub_mul, Finset.sum_sub_distrib]; ring

lemma φ_smul (c : ℤ) (α : BlChowClass n) : φ (blSmul c α) = (c : QR n) * φ α := by
  unfold φ; rw [← mkQ_C, ← map_mul]; congr 1
  simp only [Q, blSmul, chowSmul, map_mul, mul_add, Finset.mul_sum, mul_assoc]

lemma φ_one : φ (blOne n) = 1 := by
  unfold φ; rw [← map_one (mkQ n)]; congr 1
  simp [Q, blOne, chowOne]

lemma φ_pow (α : BlChowClass n) : ∀ k, φ (blPow α k) = φ α ^ k
  | 0 => by rw [blPow, φ_one, pow_zero]
  | k + 1 => by rw [blPow, φ_mul, φ_pow α k]; exact (pow_succ' _ _).symm

lemma Q_sum {M : ℕ} (v : Fin M → BlChowClass n) :
    Q (n := n) ⟨fun k => finSumInt (fun j => (v j).hPart k),
      fun k => finSumInt (fun j => (v j).ePart k)⟩ = ∑ j, Q (v j) := by
  simp only [Q, finSumInt_eq, map_sum, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma φ_unitInv (α : BlChowClass n) :
    φ (blUnitInv α) = ∑ j : Fin (n + 1), (1 - φ α) ^ (j : ℕ) := by
  have h := Q_sum (n := n) (fun j : Fin (n + 1) => blPow (blSub (blOne n) α) j.1)
  unfold φ
  have e : Q (blUnitInv α) = Q (n := n) ⟨fun k => finSumInt (fun j : Fin (n + 1) =>
      (blPow (blSub (blOne n) α) j.1).hPart k), fun k => finSumInt (fun j : Fin (n + 1) =>
      (blPow (blSub (blOne n) α) j.1).ePart k)⟩ := rfl
  rw [e]
  refine (congrArg (mkQ n) h).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change φ _ = _
  rw [φ_pow, φ_sub, φ_one]; rfl

lemma Q_E (k : ℕ) : Q (blE (k + 1)) = X := by
  simp [Q, blE, chowZero]

lemma φ_E (k : ℕ) : φ (blE (k + 1)) = xQ (k + 1) := by
  unfold φ; rw [Q_E]; rfl

lemma twist_zero (m : ℤ) : blTwistE n m (blZero n) = blZero n := by
  unfold blTwistE blZero
  simp only [blSmul, chowSmul, chowZero, zero_mul, finSumInt_eq, Finset.sum_const_zero, add_zero]
  rfl

lemma blMul_zero (α : BlChowClass n) : blMul α (blZero n) = blZero n := by
  have h : chowMul α.hPart (chowZero n) = chowZero n :=
    ψ_inj (by rw [ψ_mul, ψ_zero, mul_zero])
  have h2 : ∀ k, chowZero n k = 0 := fun _ => rfl
  simp only [blMul, blZero, h, h2, mul_zero, add_zero, finSumInt_eq,
    Finset.sum_const_zero]

lemma part7 (n : ℕ) (hn : 1 ≤ n) :
    blResidualSegre n 1 (blZero n) = segreCompleteInt n (List.replicate n 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set inv := blLinearEInv (k + 1) 1 with hinv
  set sE := blMul (blSmul 1 (blE (k + 1))) inv with hsE
  have hrem : blMul inv (blTwistE (k + 1) 1 (blZero (k + 1))) = blZero (k + 1) := by
    rw [twist_zero, blMul_zero]
  have hEh : ∀ i, sE.hPart i = 0 := by
    intro i
    have : sE.hPart = chowZero (k + 1) := ψ_inj (by
      show ψ (chowMul (chowSmul 1 (chowZero (k + 1))) inv.hPart) = ψ (chowZero (k + 1))
      rw [ψ_mul, ψ_smul, ψ_zero, mul_zero, zero_mul])
    rw [this]; rfl
  have hφE : φ sE = mkQ (k + 1)
      (∑ j : Fin (k + 1 + 1), C ((-1 : ℤ) ^ (j : ℕ)) * X ^ ((j : ℕ) + 1)) := by
    rw [hsE, φ_mul, φ_smul, φ_E, hinv, blLinearEInv, φ_unitInv, φ_add, φ_one, φ_smul, φ_E,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, mkQ_C, map_pow]
    change _ = _ * xQ (k + 1) ^ _
    simp only [Int.cast_one, one_mul]
    rw [show (1 : QR (k + 1)) - (1 + xQ (k + 1)) = (-1) * xQ (k + 1) by ring,
      mul_pow (-1 : QR (k + 1)) (xQ (k + 1)) (j : ℕ), pow_succ (xQ (k + 1)) (j : ℕ)]
    push_cast; ring
  have hEe : sE.ePart ⟨k, by omega⟩ = (-1) ^ k := by
    have h := (mk_eq_iff (Q sE) _).1 hφE (k + 1) (by omega)
    rw [coeffQs sE k (by omega), finset_sum_coeff] at h
    rw [h]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'; apply hb; ext; simp only []; omega
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hR : ψ (segreCompleteInt (k + 1) (List.replicate (k + 1) 1)) = mkQ (k + 1) (X ^ (k + 1)) := by
    rw [ψ_segCI, List.map_replicate, List.prod_replicate, map_pow]
    change (((1 : ℤ) : QR (k + 1)) * xQ (k + 1) * ιQ (k + 1) 1) ^ (k + 1) = xQ (k + 1) ^ (k + 1)
    have h := ι_spec (n := k + 1) 1
    have hx := xQ_pow (n := k + 1)
    have key : ∀ j : ℕ, xQ (k + 1) ^ (k + 1) * ιQ (k + 1) 1 ^ j = xQ (k + 1) ^ (k + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ (ιQ (k + 1) 1) j, ← mul_assoc, ih]
        linear_combination xQ (k + 1) ^ (k + 1) * h - ιQ (k + 1) 1 * hx
    rw [Int.cast_one, one_mul, mul_pow, key]
  funext i
  have hRi := (ψ_eq_mk _ _).1 hR i.1 i.2
  rw [hRi, coeff_X_pow]
  show blPushforward (blAdd sE (blMul inv (blTwistE (k + 1) 1 (blZero (k + 1))))) i = _
  rw [hrem]
  show (if i.1 = k + 1 then (blAdd sE (blZero (k + 1))).hPart i +
      (-1 : ℤ) ^ k * (blAdd sE (blZero (k + 1))).ePart ⟨k, by omega⟩
    else (blAdd sE (blZero (k + 1))).hPart i) = _
  have e1 : (blAdd sE (blZero (k + 1))).hPart i = 0 := by
    show sE.hPart i + 0 = 0; rw [hEh, add_zero]
  have e2 : (blAdd sE (blZero (k + 1))).ePart ⟨k, by omega⟩ = (-1) ^ k := by
    show sE.ePart ⟨k, _⟩ + 0 = _; rw [hEe, add_zero]
  rw [e1, e2]
  split_ifs
  · rw [zero_add, ← mul_pow]; norm_num
  · rfl

end Bl

end OMA.P250782

open OMA.P250782 in
theorem OMA.solution : type_of% @OMA.S_mo_250782.main := by
  refine ⟨fun n α β γ d d1 d2 => part1 n α β γ d d1 d2, ?_, conc3a, fun n hn d1 d2 h1 h2 =>
    part3b n hn d1 d2 h1 h2, conc4, fun n d1 d2 => aluffi d1 d2, fun n ds1 ds2 => part6 n ds1 ds2,
    fun n hn => part7 n hn, conc8⟩
  refine ⟨conc2, ?_⟩
  rintro ⟨F, h1, h2⟩
  exact conc2 (h1.symm.trans h2)
