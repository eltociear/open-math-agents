import OMAStatements.S_mo_226267
import Mathlib

namespace OMA.P_mo_226267
open OMA.S_mo_226267

theorem sumFin_eq : ∀ {n : Nat} (f : Fin n → Nat), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by
    rw [sumFin, sumFin_eq, Fin.sum_univ_castSucc]
    rfl

/-- per-fiber bound -/
theorem fiber_bound (c : MultisectionCover) (i : Fin c.s) :
    c.mult i ∣ c.d ∧ c.d - c.d / c.mult i ≤ sumFin (fun j => c.ramIdx i j - 1) := by
  have hs := c.hram_sum i
  rw [sumFin_eq] at hs
  rw [sumFin_eq]
  refine ⟨?_, ?_⟩
  · rw [← hs]
    exact Finset.dvd_sum (fun j _ => c.hram_dvd i j)
  · have h1 : (∑ j, (c.ramIdx i j - 1)) + c.fiberSize i = c.d := by
      rw [← hs]
      have : ∑ j, c.ramIdx i j = ∑ j : Fin (c.fiberSize i), ((c.ramIdx i j - 1) + 1) :=
        Finset.sum_congr rfl (fun j _ => by have := c.hram_pos i j; omega)
      rw [this, Finset.sum_add_distrib]
      simp
    have h2 : c.fiberSize i * c.mult i ≤ c.d := by
      rw [← hs]
      have : ∑ _j : Fin (c.fiberSize i), c.mult i ≤ ∑ j, c.ramIdx i j :=
        Finset.sum_le_sum (fun j _ => Nat.le_of_dvd (c.hram_pos i j) (c.hram_dvd i j))
      simpa using this
    have h3 : c.fiberSize i ≤ c.d / c.mult i :=
      (Nat.le_div_iff_mul_le (by have := c.hmult i; omega)).2 h2
    have := Nat.div_le_self c.d (c.mult i)
    omega

theorem defect_le (c : MultisectionCover) : orbifoldDefect c ≤ 2 * c.d - 2 := by
  refine le_trans ?_ c.hRH
  unfold orbifoldDefect
  rw [sumFin_eq, sumFin_eq]
  exact Finset.sum_le_sum (fun i _ => (fiber_bound c i).2)

theorem q_facts (c : MultisectionCover) (i : Fin c.s) :
    c.d / c.mult i * c.mult i = c.d ∧ 1 ≤ c.d / c.mult i ∧ c.d / c.mult i * 2 ≤ c.d := by
  have hdvd := (fiber_bound c i).1
  have hm := c.hmult i
  have hd := c.hd
  have e : c.d / c.mult i * c.mult i = c.d := Nat.div_mul_cancel hdvd
  refine ⟨e, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (c.d / c.mult i) with h | h
    · rw [h] at e; omega
    · exact h
  · calc c.d / c.mult i * 2 ≤ c.d / c.mult i * c.mult i := Nat.mul_le_mul_left _ hm
      _ = c.d := e

theorem two_mul_term (c : MultisectionCover) (i : Fin c.s) :
    c.d ≤ 2 * (c.d - c.d / c.mult i) := by
  have := (q_facts c i).2.2
  omega

theorem ds_le (c : MultisectionCover) : c.d * c.s ≤ 4 * c.d - 4 := by
  have h1 := defect_le c
  unfold orbifoldDefect at h1
  rw [sumFin_eq] at h1
  have h2 : ∑ _i : Fin c.s, c.d ≤ ∑ i : Fin c.s, 2 * (c.d - c.d / c.mult i) :=
    Finset.sum_le_sum (fun i _ => two_mul_term c i)
  rw [← Finset.mul_sum] at h2
  simp at h2
  rw [mul_comm]
  omega

theorem s_le (c : MultisectionCover) : c.s ≤ 3 := by
  have h := ds_le c
  have hd := c.hd
  by_contra hs
  push Not at hs
  have : c.d * 4 ≤ c.d * c.s := Nat.mul_le_mul_left _ hs
  omega

theorem defect_lt (c : MultisectionCover) : orbifoldDefect c ≤ c.s * (c.d - 1) := by
  unfold orbifoldDefect
  rw [sumFin_eq]
  have : ∑ i : Fin c.s, (c.d - c.d / c.mult i) ≤ ∑ _i : Fin c.s, (c.d - 1) :=
    Finset.sum_le_sum (fun i _ => by have := (q_facts c i).2.1; omega)
  simpa using this

theorem euler_pos : ∀ L : List KodairaFiber, sumListEuler L ≠ 0 → ∃ F ∈ L, 1 ≤ F.euler
  | [], h => by simp [sumListEuler] at h
  | F :: rest, h => by
    by_cases hF : 1 ≤ F.euler
    · exact ⟨F, by simp, hF⟩
    · have : sumListEuler rest ≠ 0 := by simp [sumListEuler] at h; omega
      obtain ⟨G, hG, h1⟩ := euler_pos rest this
      exact ⟨G, by simp [hG], h1⟩

theorem euler_bound : ∀ L : List KodairaFiber, (∀ F ∈ L, F.euler ≤ 10) →
    sumListEuler L ≤ 10 * (L.filter (fun F => decide (1 ≤ F.euler))).length
  | [], _ => by simp [sumListEuler]
  | F :: rest, h => by
    have ih := euler_bound rest (fun G hG => h G (by simp [hG]))
    have hF := h F (by simp)
    by_cases h1 : 1 ≤ F.euler
    · simp [List.filter_cons, h1, sumListEuler]; omega
    · simp [List.filter_cons, h1, sumListEuler]; omega

theorem part2 (c : MultisectionCover) (chi : Nat) (h : 2 * c.d ≤ chi * c.d + orbifoldDefect c) :
    1 ≤ chi ∧
        (chi = 1 → 2 ≤ c.s ∧ c.s ≤ 3 ∧ 2 ≤ c.d) ∧
        (chi = 1 → (chi * c.d + orbifoldDefect c = 2 * c.d ↔ c.s = 2 ∧ ∀ i : Fin c.s, c.mult i = 2)) := by
  have hdef := defect_le c
  have hd := c.hd
  have hs3 := s_le c
  have hlt := defect_lt c
  have hchi : 1 ≤ chi := by
    rcases Nat.eq_zero_or_pos chi with h0 | h0
    · subst h0; simp at h; omega
    · exact h0
  have hs2 : chi = 1 → 2 ≤ c.s := by
    intro h1; subst h1
    by_contra hs; push Not at hs
    have : c.s * (c.d - 1) ≤ 1 * (c.d - 1) := Nat.mul_le_mul_right _ (by omega)
    simp at h; omega
  refine ⟨hchi, fun h1 => ⟨hs2 h1, hs3, ?_⟩, fun h1 => ?_⟩
  · by_contra hd2
    have hd1 : c.d = 1 := by omega
    have := ds_le c
    rw [hd1] at this
    have := hs2 h1
    omega
  · have hs := hs2 h1
    subst h1
    have hsum2 : ∑ _i : Fin c.s, c.d ≤ ∑ i : Fin c.s, 2 * (c.d - c.d / c.mult i) :=
      Finset.sum_le_sum (fun i _ => two_mul_term c i)
    rw [← Finset.mul_sum] at hsum2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum2
    have hD : orbifoldDefect c = ∑ i, (c.d - c.d / c.mult i) := by
      unfold orbifoldDefect; rw [sumFin_eq]
    rw [hD] at h ⊢
    constructor
    · intro he
      have hs2' : c.s = 2 := by
        have h3 : c.s * c.d ≤ 2 * c.d := by omega
        have := Nat.le_of_mul_le_mul_right h3 (by omega : 0 < c.d)
        omega
      refine ⟨hs2', fun i => ?_⟩
      have hsplit : ∑ j : Fin c.s, (2 * (c.d - c.d / c.mult j) - c.d) + ∑ _j : Fin c.s, c.d =
          ∑ j : Fin c.s, 2 * (c.d - c.d / c.mult j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by have := two_mul_term c j; omega)
      rw [← Finset.mul_sum] at hsplit
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsplit
      have hz : ∑ j : Fin c.s, (2 * (c.d - c.d / c.mult j) - c.d) = 0 := by
        have : c.s * c.d = 2 * c.d := by rw [hs2']
        omega
      have hi := (Finset.sum_eq_zero_iff.1 hz) i (Finset.mem_univ _)
      have qi := q_facts c i
      have hq2 : c.d / c.mult i * 2 = c.d := by omega
      have : c.d / c.mult i * c.mult i = c.d / c.mult i * 2 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · rintro ⟨hs', hm⟩
      have : ∑ i : Fin c.s, (c.d - c.d / c.mult i) = ∑ _i : Fin c.s, (c.d - c.d / 2) :=
        Finset.sum_congr rfl (fun i _ => by rw [hm i])
      rw [this]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hs']
      have h2 := (fiber_bound c ⟨0, by omega⟩).1
      rw [hm] at h2
      omega

theorem part1_s3 (c : MultisectionCover) : ∀ hs : c.s = 3,
        let m0 := c.mult ⟨0, by omega⟩
        let m1 := c.mult ⟨1, by omega⟩
        let m2 := c.mult ⟨2, by omega⟩
        m0 ≤ m1 → m1 ≤ m2 →
          IsPlatonicTriple m0 m1 m2 ∧
          (m0 = 2 ∧ m1 = 2 → 2 * m2 ≤ c.d) ∧
          (m0 = 2 ∧ m1 = 3 ∧ m2 = 3 → 12 ≤ c.d) ∧
          (m0 = 2 ∧ m1 = 3 ∧ m2 = 4 → 24 ≤ c.d) ∧
          (m0 = 2 ∧ m1 = 3 ∧ m2 = 5 → 60 ≤ c.d) := by
  intro hs
  have hdef := defect_le c
  have qf := q_facts c
  have hd := c.hd
  have hm := c.hmult
  obtain ⟨d, hd', s, mult, hmult, fiberSize, ramIdx, hpos, hdvd, hsum, hRH⟩ := c
  try simp only at hs qf hdef hd hm ⊢
  subst hs
  simp only [orbifoldDefect, sumFin] at hdef
  intro h01 h12
  have q0 := qf 0
  have q1 := qf 1
  have q2 := qf 2
  have m0 := hm 0
  simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at q0 q1 q2 hdef h01 h12 m0 ⊢
  set a0 := mult 0
  set a1 := mult 1
  set a2 := mult 2
  set p0 := d / a0
  set p1 := d / a1
  set p2 := d / a2
  have key : p0 + p1 + p2 ≥ d + 2 := by omega
  have le0 : ∀ k, k ≤ a0 → p0 * k ≤ d := fun k hk => (Nat.mul_le_mul_left _ hk).trans q0.1.le
  have le1 : ∀ k, k ≤ a1 → p1 * k ≤ d := fun k hk => (Nat.mul_le_mul_left _ hk).trans q1.1.le
  have le2 : ∀ k, k ≤ a2 → p2 * k ≤ d := fun k hk => (Nat.mul_le_mul_left _ hk).trans q2.1.le
  have ha0 : a0 = 2 := by
    by_contra hne
    have := le0 3 (by omega)
    have := le1 3 (by omega)
    have := le2 3 (by omega)
    omega
  have ha1 : a1 ≤ 3 := by
    by_contra hne
    have := le1 4 (by omega)
    have := le2 4 (by omega)
    omega
  have ha2 : a1 = 3 → a2 ≤ 5 := by
    intro h3
    by_contra hne
    have := le1 3 (by omega)
    have := le2 6 (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold IsPlatonicTriple
    rcases (show a1 = 2 ∨ a1 = 3 by omega) with h | h
    · left; omega
    · have := ha2 h
      right
      rcases (show a2 = 3 ∨ a2 = 4 ∨ a2 = 5 by omega) with h' | h' | h'
      · left; omega
      · right; left; omega
      · right; right; omega
  · rintro ⟨-, h1⟩
    rw [h1] at q1
    rw [ha0] at q0
    have hp2 : 2 ≤ p2 := by omega
    calc 2 * a2 ≤ p2 * a2 := Nat.mul_le_mul_right _ hp2
      _ = d := q2.1
  · rintro ⟨-, h1, h2⟩
    rw [h1] at q1; rw [h2] at q2; rw [ha0] at q0
    omega
  · rintro ⟨-, h1, h2⟩
    rw [h1] at q1; rw [h2] at q2; rw [ha0] at q0
    omega
  · rintro ⟨-, h1, h2⟩
    rw [h1] at q1; rw [h2] at q2; rw [ha0] at q0
    omega

theorem part1 (c : MultisectionCover) :
      (∀ i : Fin c.s, c.mult i ∣ c.d) ∧
      orbifoldDefect c ≤ 2 * c.d - 2 ∧
      c.d * c.s ≤ 4 * c.d - 4 ∧
      c.s ≤ 3 ∧
      (c.d = 1 → c.s = 0) ∧
      (c.d = 2 → c.s ≤ 2 ∧ ∀ i : Fin c.s, c.mult i = 2) ∧
      (c.d = 3 → c.s ≤ 2 ∧ ∀ i : Fin c.s, c.mult i = 3) := by
  have hds := ds_le c
  refine ⟨fun i => (fiber_bound c i).1, defect_le c, hds, s_le c, ?_, ?_, ?_⟩
  · intro h; rw [h] at hds; omega
  · intro h
    refine ⟨by rw [h] at hds; omega, fun i => ?_⟩
    have h1 := (fiber_bound c i).1
    have h2 := c.hmult i
    rw [h] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  · intro h
    refine ⟨by rw [h] at hds; omega, fun i => ?_⟩
    have h1 := (fiber_bound c i).1
    have h2 := c.hmult i
    rw [h] at h1
    have := Nat.le_of_dvd (by omega) h1
    interval_cases hm : c.mult i
    · norm_num at h1
    · rfl

/-- three multiple fibers with constant ramification -/
def cov3 (d : Nat) (hd : 1 ≤ d) (m : Fin 3 → Nat) (hm : ∀ i, 2 ≤ m i)
    (hsum : ∀ i, d / m i * m i = d)
    (hRH : (d / m 0) * (m 0 - 1) + (d / m 1) * (m 1 - 1) + (d / m 2) * (m 2 - 1) ≤ 2 * d - 2) :
    MultisectionCover where
  d := d
  hd := hd
  s := 3
  mult := m
  hmult := hm
  fiberSize i := d / m i
  ramIdx i _ := m i
  hram_pos i _ := by have := hm i; omega
  hram_dvd i _ := dvd_refl _
  hram_sum i := by rw [sumFin_eq]; simp [hsum i]
  hRH := by
    simp only [sumFin, sumFin_eq]
    simpa using hRH

theorem part3 :
    ((∃ c : MultisectionCover, c.d = 1 ∧ c.s = 0) ∧
     (∃ c : MultisectionCover, c.d = 2 ∧ c.s = 2 ∧ orbifoldDefect c = 2 ∧ ∀ i : Fin c.s, c.mult i = 2) ∧
     (∀ m : Nat, 2 ≤ m →
       ∃ c : MultisectionCover, ∃ hs : c.s = 3,
         c.d = 2 * m ∧
         c.mult ⟨0, by omega⟩ = 2 ∧
         c.mult ⟨1, by omega⟩ = 2 ∧
         c.mult ⟨2, by omega⟩ = m) ∧
     (∃ c : MultisectionCover, ∃ hs : c.s = 3,
       c.d = 12 ∧ c.mult ⟨0, by omega⟩ = 2 ∧ c.mult ⟨1, by omega⟩ = 3 ∧ c.mult ⟨2, by omega⟩ = 3) ∧
     (∃ c : MultisectionCover, ∃ hs : c.s = 3,
       c.d = 24 ∧ c.mult ⟨0, by omega⟩ = 2 ∧ c.mult ⟨1, by omega⟩ = 3 ∧ c.mult ⟨2, by omega⟩ = 4) ∧
     (∃ c : MultisectionCover, ∃ hs : c.s = 3,
       c.d = 60 ∧ c.mult ⟨0, by omega⟩ = 2 ∧ c.mult ⟨1, by omega⟩ = 3 ∧ c.mult ⟨2, by omega⟩ = 5)) := by
  refine ⟨⟨⟨1, le_refl _, 0, Fin.elim0, fun i => Fin.elim0 i, Fin.elim0, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [sumFin]⟩, rfl, rfl⟩,
    ⟨⟨2, by norm_num, 2, fun _ => 2, fun _ => le_refl _, fun _ => 1, fun _ _ => 2,
      fun _ _ => by norm_num, fun _ _ => dvd_refl _, fun _ => by simp [sumFin],
      by simp [sumFin]⟩, rfl, rfl, by simp [orbifoldDefect, sumFin], fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro m hm
    refine ⟨cov3 (2 * m) (by omega) ![2, 2, m] (fun i => by fin_cases i <;> simp <;> omega)
      (fun i => by
        fin_cases i
        · simp; omega
        · simp; omega
        · simp [Nat.mul_div_cancel _ (show 0 < m by omega)]; try ring)
      (by simp [Nat.mul_div_cancel _ (show 0 < m by omega)]; omega), rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨cov3 12 (by norm_num) ![2, 3, 3] (by decide) (by decide) (by decide),
      rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨cov3 24 (by norm_num) ![2, 3, 4] (by decide) (by decide) (by decide),
      rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨cov3 60 (by norm_num) ![2, 3, 5] (by decide) (by decide) (by decide),
      rfl, rfl, rfl, rfl, rfl⟩

theorem part4 (B : BlowupCurveData) :
      (B.arithGenus = 0 → B.selfInt ≤ -2) ∧
      (0 ≤ B.selfInt → 1 ≤ B.arithGenus) ∧
      (strictSelfInt B = 0 → 1 ≤ B.t → 1 ≤ B.selfInt) ∧
      (strictSelfInt B = -2 → strictGenus B = 0 →
        (B.t = 0 ∧ B.selfInt = -2) ∨
        ((∃ j : Fin B.t, 2 ≤ B.mult j) ∧ 2 ≤ B.selfInt ∧ 1 ≤ B.arithGenus)) := by
  obtain ⟨S, K, g, t, mult, hpos, hK, hAdj⟩ := B
  simp only [strictSelfInt, strictGenus, sumFin_eq]
  refine ⟨fun h => by rw [h] at hAdj; push_cast at hAdj; omega,
    fun h => by
      by_contra h'; push Not at h'
      have : g = 0 := by omega
      subst this; push_cast at hAdj; omega, ?_, ?_⟩
  · intro h ht
    have : mult ⟨0, ht⟩ * mult ⟨0, ht⟩ ≤ ∑ j, mult j * mult j :=
      Finset.single_le_sum (f := fun j => mult j * mult j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    have h1 := hpos ⟨0, ht⟩
    have : 1 ≤ mult ⟨0, ht⟩ * mult ⟨0, ht⟩ := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · intro h1 h2
    by_cases hex : ∃ j : Fin t, 2 ≤ mult j
    · right
      obtain ⟨j, hj⟩ := hex
      refine ⟨⟨j, hj⟩, ?_, ?_⟩
      · have : mult j * mult j ≤ ∑ j, mult j * mult j :=
          Finset.single_le_sum (f := fun j => mult j * mult j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
        have : 4 ≤ mult j * mult j := Nat.mul_le_mul hj hj
        omega
      · have : mult j * (mult j - 1) / 2 ≤ ∑ j, mult j * (mult j - 1) / 2 :=
          Finset.single_le_sum (f := fun j => mult j * (mult j - 1) / 2) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
        have : 2 ≤ mult j * (mult j - 1) := by
          have : 1 ≤ mult j - 1 := by omega
          calc 2 = 2 * 1 := by norm_num
            _ ≤ mult j * (mult j - 1) := Nat.mul_le_mul hj this
        omega
    · left
      push Not at hex
      have hall : ∀ j, mult j = 1 := fun j => by have := hpos j; have := hex j; omega
      simp only [hall] at h1 h2
      simp at h1 h2
      omega

end OMA.P_mo_226267

open OMA.P_mo_226267 OMA.S_mo_226267 in
/-- Per-fiber Riemann–Hurwitz bound `d - d/m ≤ Σ (e-1)` plus omega case analysis; explicit covers. -/
theorem OMA.solution : type_of% @OMA.S_mo_226267.main :=
  ⟨fun c => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := part1 c
      exact ⟨a1, a2, a3, a4, a5, a6, a7, part1_s3 c⟩,
    fun c chi h => by
      obtain ⟨b1, b2, b3⟩ := part2 c chi h
      have hdef := defect_le c
      refine ⟨b1, b2, b3, fun L _ hL => ⟨?_, fun h10 => ?_⟩⟩
      · have hne : sumListEuler L ≠ 0 := by rw [hL]; omega
        obtain ⟨F, hF, h1⟩ := euler_pos L hne
        refine ⟨F, hF, ?_, h1⟩
        cases F <;> simp_all [KodairaFiber.isSmoothMultiple, KodairaFiber.euler]
      · have := euler_bound L h10
        omega,
    part3, part4⟩
