import OMAStatements.S_mo_114483
import Mathlib

namespace OMA.S_mo_114483.Aux
open OMA.S_mo_114483 Polynomial

theorem natFact_eq (n : ℕ) : natFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natFact, ih, Nat.factorial_succ]

theorem iter_sub (es : List ℕ) (f g : ℤ → ℤ) (t : ℤ) :
    iterDiff es (fun s => f s - g s) t = iterDiff es f t - iterDiff es g t := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih => simp only [iterDiff, ih]; ring

theorem iter_shift (es : List ℕ) (f : ℤ → ℤ) (d t : ℤ) :
    iterDiff es (fun s => f (s - d)) t = iterDiff es f (t - d) := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih => simp only [iterDiff, ih]; ring_nf

theorem iter_cons (d : ℕ) (es : List ℕ) (f : ℤ → ℤ) (t : ℤ) :
    iterDiff (d :: es) f t = iterDiff es (fun s => f s - f (s - d)) t := by
  rw [iter_sub, iter_shift]; rfl

theorem coeff_comp (p : ℤ[X]) (d : ℤ) (n j : ℕ) (hp : p.natDegree < n) :
    (p.comp (X - C d)).coeff j =
      ∑ k ∈ Finset.range n, p.coeff k * ((-d) ^ (k - j) * (k.choose j : ℤ)) := by
  conv_lhs => rw [p.as_sum_range' n hp]
  rw [Polynomial.sum_comp, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, sub_eq_add_neg, ← C_neg,
    Polynomial.coeff_X_add_C_pow]

theorem key_coeffs (m : ℕ) (p : ℤ[X]) (d : ℤ) (hp : p.natDegree ≤ m + 2) :
    let q := p - p.comp (X - C d)
    q.natDegree ≤ m + 1 ∧ q.coeff (m + 1) = (m + 2) * d * p.coeff (m + 2) ∧
      2 * q.coeff m = 2 * (m + 1) * d * p.coeff (m + 1) - (m + 2) * (m + 1) * d ^ 2 * p.coeff (m + 2) := by
  intro q
  have hlt : p.natDegree < m + 3 := by omega
  have hc : ∀ j, (p.comp (X - C d)).coeff j =
      ∑ k ∈ Finset.range (m + 3), p.coeff k * ((-d) ^ (k - j) * (k.choose j : ℤ)) :=
    fun j => coeff_comp p d (m + 3) j hlt
  have hlow : ∀ j, ∑ k ∈ Finset.range j, p.coeff k * ((-d) ^ (k - j) * (k.choose j : ℤ)) = 0 := by
    intro j
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt hk]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have hj' : m + 2 ≤ j := by exact_mod_cast hj
    simp only [q, Polynomial.coeff_sub, hc]
    rcases Nat.eq_or_lt_of_le hj' with h | h
    · subst h
      rw [Finset.sum_range_succ, hlow]; simp
    · have h1 : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, Finset.sum_eq_zero]
      · simp
      · intro k hk; rw [Finset.mem_range] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · simp only [q, Polynomial.coeff_sub, hc]
    rw [show m + 3 = (m + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, hlow]
    simp [Nat.choose_succ_self_right]
    push_cast; ring
  · simp only [q, Polynomial.coeff_sub, hc]
    rw [show m + 3 = m + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hlow]
    have h2n : (m + 2).choose m * 2 = (m + 2) * (m + 1) := by
      rw [show m + 2 = m + 2 from rfl, Nat.choose_symm_add, Nat.choose_two_right,
        show m + 2 - 1 = m + 1 by omega]
      apply Nat.div_mul_cancel
      have := Nat.even_mul_succ_self (m + 1)
      rw [mul_comm] at this
      exact this.two_dvd
    have h2 : ((m + 2).choose m : ℤ) * 2 = (m + 2) * (m + 1) := by exact_mod_cast h2n
    simp [Nat.choose_succ_self_right]
    push_cast
    linear_combination (-(d ^ 2) * p.coeff (m + 2)) * h2

theorem G (ds : List ℕ) (p : ℤ[X]) (t : ℤ) (hp : p.natDegree ≤ ds.length + 1) :
    2 * iterDiff ds (fun s => p.eval s) t =
      2 * (natFact (ds.length + 1) : ℤ) * (listProd ds : ℤ) * p.coeff (ds.length + 1) * t +
      2 * (natFact ds.length : ℤ) * (listProd ds : ℤ) * p.coeff ds.length -
      (natFact (ds.length + 1) : ℤ) * (listProd ds : ℤ) * p.coeff (ds.length + 1) *
        (listSum ds : ℤ) := by
  induction ds generalizing p t with
  | nil =>
    simp only [iterDiff, List.length_nil, natFact, listProd, listSum]
    rw [Polynomial.eval_eq_sum_range' (n := 2) (by simp at hp; omega)]
    simp [Finset.sum_range_succ]; ring
  | cons d ds ih =>
    simp only [List.length_cons] at hp ⊢
    obtain ⟨hq, hq1, hq0⟩ := key_coeffs ds.length p d hp
    rw [iter_cons]
    have heval : (fun s => p.eval s - p.eval (s - (d : ℤ))) =
        (fun s => (p - p.comp (X - C (d : ℤ))).eval s) := by
      funext s; simp
    rw [heval, ih _ t hq]
    simp only [natFact, listProd, listSum]
    push_cast
    linear_combination
      (2 * ((ds.length : ℤ) + 1) * (natFact ds.length : ℤ) * (listProd ds : ℤ) * t -
        ((ds.length : ℤ) + 1) * (natFact ds.length : ℤ) * (listProd ds : ℤ) * (listSum ds : ℤ)) * hq1 +
      (natFact ds.length : ℤ) * (listProd ds : ℤ) * hq0

noncomputable def fpP (c : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => (X + C (c - n)) * fpP c n

theorem fpP_eval (c t : ℤ) (n : ℕ) : (fpP c n).eval t = fallingProd (t + c) n := by
  induction n with
  | zero => simp [fpP, fallingProd]
  | succ n ih => simp only [fpP, fallingProd, eval_mul, eval_add, eval_X, eval_C, ih]; ring

theorem fpP_deg (c : ℤ) (n : ℕ) : (fpP c n).natDegree ≤ n := by
  induction n with
  | zero => simp [fpP]
  | succ n ih =>
    simp only [fpP]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : (X + C (c - (n : ℤ))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [natDegree_X, natDegree_C]; simp
    omega

theorem coeff_lin_mul (e : ℤ) (q : ℤ[X]) (k : ℕ) :
    ((X + C e) * q).coeff (k + 1) = q.coeff k + e * q.coeff (k + 1) := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

theorem fpP_coeffs (c : ℤ) (n : ℕ) :
    (fpP c n).coeff n = 1 ∧ 2 * (fpP c (n + 1)).coeff n = 2 * ((n : ℤ) + 1) * c - ((n : ℤ) + 1) * n := by
  induction n with
  | zero => simp [fpP]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have htop : (fpP c (n + 1)).coeff (n + 1) = 1 := by
      simp only [fpP]
      rw [coeff_lin_mul, h1, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (fpP_deg c n) (Nat.lt_succ_self n))]
      ring
    refine ⟨htop, ?_⟩
    rw [show fpP c (n + 1 + 1) = (X + C (c - ((n + 1 : ℕ) : ℤ))) * fpP c (n + 1) from rfl,
      coeff_lin_mul, htop]
    push_cast
    linear_combination h2

theorem hdeg (d1 d2 d3 a1 a2 : ℕ) (h : a1 + a2 = d1 + d2 + d3) :
    hbDeg d1 d2 d3 a1 a2 = (d1 * d2 + d1 * d3 + d2 * d3 : ℤ) - a1 * a2 := by
  have ha2 : (a2 : ℤ) = d1 + d2 + d3 - a1 := by omega
  unfold hbDeg
  rw [show (a1 : ℤ) ^ 2 + (a2 : ℤ) ^ 2 - (d1 : ℤ) ^ 2 - (d2 : ℤ) ^ 2 - (d3 : ℤ) ^ 2 =
      2 * ((d1 * d2 + d1 * d3 + d2 * d3 : ℤ) - a1 * a2) by rw [ha2]; ring]
  exact Int.mul_ediv_cancel_left _ two_ne_zero

theorem hgen (d1 d2 d3 a1 a2 : ℕ) (h : a1 + a2 = d1 + d2 + d3) :
    6 * hbGenus d1 d2 d3 a1 a2 = 6 + (((a1 : ℤ) ^ 3 + (a2 : ℤ) ^ 3 - (d1 : ℤ) ^ 3 - (d2 : ℤ) ^ 3 - (d3 : ℤ) ^ 3)
       - 6 * ((a1 : ℤ) ^ 2 + (a2 : ℤ) ^ 2 - (d1 : ℤ) ^ 2 - (d2 : ℤ) ^ 2 - (d3 : ℤ) ^ 2)) := by
  have ha2 : (a2 : ℤ) = d1 + d2 + d3 - a1 := by omega
  have e1 : Even (((d1 : ℤ) + d2) * ((d1 : ℤ) + d3) * ((d2 : ℤ) + d3)) := by
    simp only [Int.even_mul, Int.even_add]; tauto
  have e2 : Even ((a1 : ℤ) * (a2 : ℤ) * ((a1 : ℤ) + a2)) := by
    simp only [Int.even_mul, Int.even_add]; tauto
  obtain ⟨r1, hr1⟩ := e1
  obtain ⟨r2, hr2⟩ := e2
  have hC : (a1 : ℤ) ^ 3 + (a2 : ℤ) ^ 3 - (d1 : ℤ) ^ 3 - (d2 : ℤ) ^ 3 - (d3 : ℤ) ^ 3 =
      6 * (r1 - r2) := by
    have : (a1 : ℤ) ^ 3 + (a2 : ℤ) ^ 3 - (d1 : ℤ) ^ 3 - (d2 : ℤ) ^ 3 - (d3 : ℤ) ^ 3 =
        3 * (((d1 : ℤ) + d2) * ((d1 : ℤ) + d3) * ((d2 : ℤ) + d3) -
          (a1 : ℤ) * (a2 : ℤ) * ((a1 : ℤ) + a2)) := by
      rw [ha2]; ring
    rw [this, hr1, hr2]; ring
  unfold hbGenus
  rw [hC]
  have hdvd : (6 : ℤ) ∣ 6 * (r1 - r2) -
      6 * ((a1 : ℤ) ^ 2 + (a2 : ℤ) ^ 2 - (d1 : ℤ) ^ 2 - (d2 : ℤ) ^ 2 - (d3 : ℤ) ^ 2) :=
    ⟨(r1 - r2) - ((a1 : ℤ) ^ 2 + (a2 : ℤ) ^ 2 - (d1 : ℤ) ^ 2 - (d2 : ℤ) ^ 2 - (d3 : ℤ) ^ 2),
      by ring⟩
  rw [mul_add, Int.mul_ediv_cancel' hdvd]; ring

theorem hom2 {R : Type} [CommRing R] (c x y u v : R) (α β γ δ d : ℕ) (h1 : α + β = d)
    (h2 : γ + δ = d) :
    c ^ α * x * (c ^ β * y) - c ^ γ * u * (c ^ δ * v) = c ^ d * (x * y - u * v) := by
  have E : c ^ α * c ^ β = c ^ γ * c ^ δ := by rw [← pow_add, ← pow_add, h1, h2]
  have hA : c ^ d = c ^ α * c ^ β := by rw [← pow_add, h1]
  rw [hA]; linear_combination (u * v) * E

theorem hom2n {R : Type} [CommRing R] (c x y u v : R) (α β γ δ d : ℕ) (h1 : α + β = d)
    (h2 : γ + δ = d) :
    -(c ^ α * x * (c ^ β * y) - c ^ γ * u * (c ^ δ * v)) = c ^ d * -(x * y - u * v) := by
  rw [hom2 c x y u v α β γ δ d h1 h2]; ring

end OMA.S_mo_114483.Aux

open OMA.S_mo_114483 OMA.S_mo_114483.Aux in
/-- Iterated differences lower degree by one, scaling the top coefficient by n·d and shifting
the normalized second coefficient by -d/2; applied to (t+1)⋯(t+N) this gives the Koszul formula.
Hilbert–Burch parts are polynomial identities once 2 | A and 6 | C are made explicit. -/
theorem OMA.solution : type_of% @OMA.S_mo_114483.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N ds hN hlen
    obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
    have hL : ds.length = L := by omega
    have hpb : projBinom (L + 1) = fun s => (fpP ((L + 1 : ℕ) : ℤ) (L + 1)).eval s := by
      funext s; rw [fpP_eval]; rfl
    have hdeg' : (fpP ((L + 1 : ℕ) : ℤ) (L + 1)).natDegree ≤ ds.length + 1 := by
      rw [hL]; exact fpP_deg _ _
    obtain ⟨ha, hb⟩ := fpP_coeffs ((L + 1 : ℕ) : ℤ) L
    have ha' := (fpP_coeffs ((L + 1 : ℕ) : ℤ) (L + 1)).1
    have key : ∀ t, 2 * iterDiff ds (projBinom (L + 1)) t =
        (natFact (L + 1) : ℤ) * (2 * (listProd ds : ℤ) * t -
          (listProd ds : ℤ) * ((listSum ds : ℤ) - ((L + 1 : ℕ) : ℤ) - 1)) := by
      intro t
      rw [hpb, G ds _ t hdeg', hL, ha']
      simp only [natFact]
      push_cast at hb ⊢
      linear_combination (natFact L : ℤ) * (listProd ds : ℤ) * hb
    refine ⟨key, ?_⟩
    have := key 0
    linear_combination (-1 : ℤ) * this
  · intro d1 d2 d3 a1 a2 h t
    have ha2 : (a2 : ℤ) = d1 + d2 + d3 - a1 := by omega
    have hg := hgen d1 d2 d3 a1 a2 h
    rw [hdeg d1 d2 d3 a1 a2 h]
    simp only [hbHilb6, projBinom, fallingProd]
    rw [ha2] at hg ⊢
    push_cast
    linear_combination hg
  · intro R _ h10
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d1 d2 d3 a1 a2 M hM
      obtain ⟨h1, h2, h3, h4, h5, h6, hs, m00, m10, m20, m01, m11, m21⟩ := hM
      refine ⟨fun c p => ?_, fun c p => ?_, fun c p => ?_, fun p => ?_, fun p => ?_⟩
      · simp only [hbMinor1]
        rw [m10, m21, m20, m11]
        have e1 : a1 - d2 + (a2 - d3) = d1 := by omega
        have e2 : a1 - d3 + (a2 - d2) = d1 := by omega
        exact hom2 c _ _ _ _ _ _ _ _ _ e1 e2
      · simp only [hbMinor2]
        rw [m00, m21, m20, m01]
        have e1 : a1 - d1 + (a2 - d3) = d2 := by omega
        have e2 : a1 - d3 + (a2 - d1) = d2 := by omega
        exact hom2n c _ _ _ _ _ _ _ _ _ e1 e2
      · simp only [hbMinor3]
        rw [m00, m11, m10, m01]
        have e1 : a1 - d1 + (a2 - d2) = d3 := by omega
        have e2 : a1 - d2 + (a2 - d1) = d3 := by omega
        exact hom2 c _ _ _ _ _ _ _ _ _ e1 e2
      · simp only [hbMinor1, hbMinor2, hbMinor3]; ring
      · simp only [hbMinor1, hbMinor2, hbMinor3]; ring
    · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by norm_num [hbDeg], by norm_num [hbGenus]⟩
      all_goals try (intro c p; simp [twistedCubicMat])
      refine ⟨fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0, ?_⟩
      simp [hbMinor1, twistedCubicMat, h10]
    · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by norm_num [hbDeg], by norm_num [hbGenus]⟩
      all_goals try (intro c p; simp [quarticMat66]; ring)
      refine ⟨fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0, ?_⟩
      simp [hbMinor1, quarticMat66, h10]
    · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by norm_num [hbDeg], by norm_num [hbGenus]⟩
      all_goals try (intro c p; simp [quarticMat57] <;> ring)
      refine ⟨fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0, ?_⟩
      simp [hbMinor1, quarticMat57, h10]
  · refine ⟨?_, ?_⟩
    · rintro ⟨f, hf⟩
      have e1 := hf 4 4 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      have e2 := hf 4 4 4 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      rw [e1] at e2
      norm_num [hbGenus] at e2
    · intro d hd
      have h1 : (d + 1) + (2 * d - 1) = d + d + d := by omega
      have h2 : (d + 2) + (2 * d - 2) = d + d + d := by omega
      have c1 : ((2 * d - 1 : ℕ) : ℤ) = 2 * (d : ℤ) - 1 := by omega
      have c2 : ((2 * d - 2 : ℕ) : ℤ) = 2 * (d : ℤ) - 2 := by omega
      refine ⟨?_, ?_⟩
      · rw [hdeg _ _ _ _ _ h1, hdeg _ _ _ _ _ h2, c1, c2]; push_cast; ring
      · have g1 := hgen _ _ _ _ _ h1
        have g2 := hgen _ _ _ _ _ h2
        rw [c1] at g1; rw [c2] at g2
        push_cast at g1 g2
        have : (6 : ℤ) * (2 * (hbGenus d d d (d + 1) (2 * d - 1) - hbGenus d d d (d + 2) (2 * d - 2))) =
            6 * ((3 * (d : ℤ) - 4) * ((d : ℤ) - 3)) := by
          linear_combination 2 * g1 - 2 * g2
        exact mul_left_cancel₀ (by norm_num) this
