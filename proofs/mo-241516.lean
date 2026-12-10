import OMAStatements.S_mo_241516
import Mathlib

open OMA.S_mo_241516

namespace OMA.S_mo_241516.Aux

variable {A1 A2 : Type} {Y : ThreefoldChow A1 A2}

lemma chi_curve (hY : IsThreefoldChow Y) {N : ChernChar A1 A2} (hN : IsCurveSupported Y N) :
    chiSheaf Y N = (1 / 2) * Y.mul12 Y.c1Y N.ch2 + N.ch3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, h28, _, h30, _, _⟩ := hY
  unfold chiSheaf chMul tdClass
  simp only [hN.1, hN.2, h30, h28]
  ring

lemma curve_of (hY : IsThreefoldChow Y) {E : ChernChar A1 A2} (h0 : E.ch0 = 0)
    (h1 : E.ch1 = Y.zero1) : IsCurveSupported Y E := ⟨h0, h1⟩

lemma pair_curve (hY : IsThreefoldChow Y) (M : ChernChar A1 A2) {N : ChernChar A1 A2}
    (hN : IsCurveSupported Y N) :
    chiPair Y M N = M.ch0 * chiSheaf Y N - Y.mul12 M.ch1 N.ch2 := by
  have hY' := hY
  obtain ⟨_, _, h2, _, _, _, _, h7, h8, h9, h10, _, h12, h13, _, _, _, _, h18, h19, h20, h21,
    h22, _, _, h25, _, _, h28, h29, h30, h31, _⟩ := hY'
  have hadd0 : ∀ x : A2, Y.add2 x Y.zero2 = x := fun x => by rw [h12, h13]
  have hm0 : ∀ x : A1, Y.mul11 x Y.zero1 = Y.zero2 := fun x => by rw [h22, h25]
  have hP : IsCurveSupported Y (chMul Y (chDual Y M) N) := by
    constructor
    · simp [chMul, chDual, hN.1]
    · simp only [chMul, chDual, hN.1, hN.2, h8, h9, h2]
  unfold chiPair
  rw [chi_curve hY hP, chi_curve hY hN]
  simp only [chMul, chDual, hN.1, hN.2, hm0, h19, hadd0, h29, h10, h28, h30]
  ring

lemma neg_curve (hY : IsThreefoldChow Y) {N : ChernChar A1 A2} (hN : IsCurveSupported Y N) :
    IsCurveSupported Y (chNeg Y N) := by
  have hY' := hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h9, h10, _⟩ := hY'
  constructor
  · simp [chNeg, hN.1]
  · simp only [chNeg, hN.2, h10, h9]

lemma chi_neg (hY : IsThreefoldChow Y) {N : ChernChar A1 A2} (hN : IsCurveSupported Y N) :
    chiSheaf Y (chNeg Y N) = - chiSheaf Y N := by
  have hY' := hY
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h21, _, _, _, _,
    _, _, _, h29, _, _, _⟩ := hY'
  rw [chi_curve hY (neg_curve hY hN), chi_curve hY hN]
  simp only [chNeg, h21, h29]
  ring

lemma mul12_neg2 (hY : IsThreefoldChow Y) (x : A1) (y : A2) :
    Y.mul12 x (Y.neg2 y) = - Y.mul12 x y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h21, _, _, _, _,
    _, _, _, h29, _, _, _⟩ := hY
  rw [h21, h29]; ring

lemma mul12_neg1 (hY : IsThreefoldChow Y) (x : A1) (y : A2) :
    Y.mul12 (Y.neg1 x) y = - Y.mul12 x y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h10, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, h28, _, _, _, _⟩ := hY
  rw [h10, h28]; ring

lemma twist (hY : IsThreefoldChow Y) {N : ChernChar A1 A2} (hN : IsCurveSupported Y N)
    (L : A1) :
    IsCurveSupported Y (chMul Y N (chLineBundle Y L)) ∧
      (chMul Y N (chLineBundle Y L)).ch2 = N.ch2 ∧
      chiSheaf Y (chMul Y N (chLineBundle Y L)) = chiSheaf Y N + Y.mul12 L N.ch2 := by
  have hY' := hY
  obtain ⟨_, _, h2, _, _, _, _, h7, h8, h9, h10, _, h12, h13, _, _, _, _, h18, h19, h20, h21,
    h22, _, _, h25, _, _, h28, h29, h30, h31, _⟩ := hY'
  have hC : IsCurveSupported Y (chMul Y N (chLineBundle Y L)) := by
    constructor
    · simp [chMul, chLineBundle, hN.1]
    · simp only [chMul, chLineBundle, hN.1, hN.2, h8, h9, h2, h7]
  have h2' : (chMul Y N (chLineBundle Y L)).ch2 = N.ch2 := by
    simp only [chMul, chLineBundle, hN.1, hN.2, h19, h25, h13, h18]
  refine ⟨hC, h2', ?_⟩
  rw [chi_curve hY hC, chi_curve hY hN, h2']
  simp only [chMul, chLineBundle, hN.1, hN.2, h30]
  ring

end OMA.S_mo_241516.Aux

open OMA.S_mo_241516.Aux in
/-- For curve-supported `N`, HRR reduces to `chi(M,N) = rk(M) chi(N) - c1(M)·ch2(N)`, derived from
the Chow-ring axioms; the P^3 witnesses are explicit rational computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_241516.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A1 A2 Y hY M N hN
    have hneg := neg_curve hY hN
    refine ⟨pair_curve hY M hN, ?_, ?_, fun L => twist hY hN L, ?_⟩
    · rw [pair_curve hY M hneg, chi_neg hY hN]
      simp only [chNeg, mul12_neg2 hY]
      ring
    · rw [pair_curve hY M hneg, chi_neg hY hN]
      simp only [chNeg, mul12_neg2 hY]
      constructor <;> intro h <;> linarith
    · rw [pair_curve hY _ hN, (twist hY hN _).2.2, mul12_neg1 hY]
      simp [chLineBundle]
      ring
  · intro A1 A2 Y hY M N k g hN hchi
    have hneg := neg_curve hY hN
    have hp : ∀ M' : ChernChar A1 A2,
        chiPair Y M' (chNeg Y N) = Y.mul12 M'.ch1 N.ch2 - M'.ch0 * chiSheaf Y N := by
      intro M'
      rw [pair_curve hY M' hneg, chi_neg hY hN]
      simp only [chNeg, mul12_neg2 hY]
      ring
    refine ⟨by rw [hp, hchi], ?_, ?_⟩
    · rintro rfl
      rw [hp, hchi]
      simp only [chLineBundle]
      refine ⟨by ring, ?_⟩
      constructor <;> intro h <;> linarith
    · rintro rfl rfl
      refine ⟨by rw [hchi]; ring, ?_⟩
      rw [hp, hchi]
      simp only [chLineBundle]
      ring
  · refine ⟨?_, ?_⟩
    · unfold IsThreefoldChow P3Chow
      and_intros <;> intros <;> ring
    · simp only [IsCurveSupported, chiPair, chiSheaf, chMul, chDual, chNeg, chAdd, chLineBundle,
        tdClass, chP3Line, chP3LineTwist, chP3PlaneCurve, P3Chow]
      norm_num
      and_intros
      all_goals (try intro d)
      all_goals (try and_intros)
      all_goals first
        | (intro h; linarith)
        | ring1
        | linarith
        | (ring_nf at *; linarith)
        | norm_num
