import OMAStatements.S_mo_143542
import Mathlib

namespace OMA.Sol143542
open OMA.S_mo_143542

theorem go_eq (f g : Nat → Rat) (n : Nat) : ∀ (k : Nat) (acc : Rat),
    cauchyMul.go f g n k acc = acc + ∑ i ∈ Finset.range (k + 1), f i * g (n - i)
  | 0, acc => by simp [cauchyMul.go]
  | k + 1, acc => by
    rw [cauchyMul.go, go_eq f g n k, Finset.sum_range_succ _ (k + 1)]
    ring

theorem cm_sum (f g : Nat → Rat) (n : Nat) :
    cauchyMul f g n = ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
  unfold cauchyMul
  rw [go_eq]; ring

theorem cm_ps (f g : Nat → Rat) (n : Nat) :
    cauchyMul f g n = PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.mk g) := by
  rw [cm_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.mk f) * PowerSeries.coeff j (PowerSeries.mk g))]
  simp [PowerSeries.coeff_mk]

theorem ps_cm (f g : Nat → Rat) :
    PowerSeries.mk (cauchyMul f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n; rw [PowerSeries.coeff_mk, cm_ps]

theorem sd_ps (f : Nat → Rat) (n : Nat) :
    seriesDeriv f n = PowerSeries.coeff n (PowerSeries.derivative ℚ (PowerSeries.mk f)) := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, seriesDeriv]; push_cast; ring

theorem ps_sd (f : Nat → Rat) :
    PowerSeries.mk (seriesDeriv f) = PowerSeries.derivative ℚ (PowerSeries.mk f) := by
  ext n; rw [PowerSeries.coeff_mk, sd_ps]

theorem ps_nabla (M : Rank1DMod) (f : Nat → Rat) :
    PowerSeries.mk (dmodNabla M f) = PowerSeries.derivative ℚ (PowerSeries.mk f) -
      PowerSeries.mk M.conn.coeff * PowerSeries.mk f := by
  ext n
  simp only [PowerSeries.coeff_mk, dmodNabla, seriesSub, map_sub, sd_ps, cm_ps]

theorem part3 (M : Rank1DMod) (g f : QPoly) (n : Nat) :
    seriesSub (dmodNabla M (qPolyMul g f).coeff) (cauchyMul g.coeff (dmodNabla M f.coeff)) n =
      (qPolyMul (polyDeriv g) f).coeff n := by
  show dmodNabla M (cauchyMul g.coeff f.coeff) n - cauchyMul g.coeff (dmodNabla M f.coeff) n =
    cauchyMul (seriesDeriv g.coeff) f.coeff n
  rw [← PowerSeries.coeff_mk n (dmodNabla M (cauchyMul g.coeff f.coeff)), cm_ps, cm_ps,
    ps_nabla, ps_nabla, ps_cm, ps_sd, ← map_sub, Derivation.leibniz]
  congr 1
  simp only [smul_eq_mul]
  ring

@[simp] theorem const_zero (c : Rat) : (qPolyConst c).coeff 0 = c := rfl
@[simp] theorem const_succ (c : Rat) (m : Nat) : (qPolyConst c).coeff (m + 1) = 0 := rfl

theorem cm_const (c : Rat) (u : Nat → Rat) (n : Nat) :
    cauchyMul (qPolyConst c).coeff u n = c * u n := by
  rw [cm_sum, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    simp
  · simp

theorem alg_iff (g : QPoly) :
    IsAlgebraicEnd g ↔ ∃ c : Rat, ∀ n : Nat, g.coeff n = (qPolyConst c).coeff n := by
  constructor
  · intro h
    refine ⟨g.coeff 0, fun n => ?_⟩
    cases n with
    | zero => rfl
    | succ m =>
      have := h m
      simp only [polyDeriv, seriesDeriv] at this
      rw [const_succ]
      rcases mul_eq_zero.1 this with h1 | h1
      · exfalso; have : ((m + 1 : Nat) : Rat) ≠ 0 := by positivity
        exact this h1
      · exact h1
  · rintro ⟨c, hc⟩ n
    simp only [polyDeriv, seriesDeriv]
    rw [hc (n + 1), const_succ, mul_zero]

def antideriv (q : QPoly) : QPoly where
  coeff := fun n => match n with
    | 0 => 0
    | m + 1 => q.coeff m / ((m + 1 : Nat) : Rat)
  bound := q.bound + 1
  vanish := fun n hn => by
    cases n with
    | zero => omega
    | succ m => simp only; rw [q.vanish m (by omega), zero_div]

theorem antideriv_spec (q : QPoly) (n : Nat) : (polyDeriv (antideriv q)).coeff n = q.coeff n := by
  simp only [polyDeriv, seriesDeriv, antideriv]
  have : ((n + 1 : Nat) : Rat) ≠ 0 := by positivity
  field_simp

theorem nabla_const (a : Rat) (f : Nat → Rat) (n : Nat) :
    dmodNabla ⟨qPolyConst a⟩ f n = ((n : Rat) + 1) * f (n + 1) - a * f n := by
  simp only [dmodNabla, seriesSub, seriesDeriv, cm_const]
  push_cast; ring

noncomputable def u0 (a : Rat) (n : Nat) : Rat := a ^ n / (n.factorial : Rat)

theorem u0_hor (a : Rat) : IsHorizontal ⟨qPolyConst a⟩ (u0 a) := by
  intro n
  rw [nabla_const]
  simp only [u0, Nat.factorial_succ]
  have h1 : (n.factorial : Rat) ≠ 0 := by positivity
  have h2 : ((n : Rat) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem hor_eq (a : Rat) (u : Nat → Rat) (hu : IsHorizontal ⟨qPolyConst a⟩ u) :
    ∀ n, u n = u 0 * u0 a n := by
  intro n
  induction n with
  | zero => simp [u0]
  | succ n ih =>
    have := hu n
    rw [nabla_const] at this
    have h2 : ((n : Rat) + 1) ≠ 0 := by positivity
    have h1 : (n.factorial : Rat) ≠ 0 := by positivity
    have e : u (n + 1) = a * u n / ((n : Rat) + 1) := by
      field_simp; linarith
    rw [e, ih]
    simp only [u0, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem iso_const (a : Rat) : HasIsoDeRhamEnd ⟨qPolyConst a⟩ := by
  refine ⟨fun q => ⟨antideriv q, antideriv_spec q⟩, ?_, ?_, ?_⟩
  · intro v
    let u : Nat → Rat := fun n => Nat.rec 0 (fun m um => (v m + a * um) / ((m : Rat) + 1)) n
    refine ⟨u, fun n => ?_⟩
    rw [nabla_const]
    show ((n : Rat) + 1) * ((v n + a * u n) / ((n : Rat) + 1)) - a * u n = v n
    have h2 : ((n : Rat) + 1) ≠ 0 := by positivity
    field_simp
    ring
  · refine ⟨u0 a, u0_hor a, ⟨0, by simp [u0]⟩, fun u hu => ⟨u 0, fun n => ?_⟩⟩
    rw [hor_eq a u hu n]; rfl
  · intro c
    refine ⟨qPolyConst c, (alg_iff _).2 ⟨c, fun _ => rfl⟩, fun u _ n => by
      rw [cm_const]; rfl, ?_⟩
    intro g' hg' hmul n
    obtain ⟨c', hc'⟩ := (alg_iff g').1 hg'
    have h0 := hmul (u0 a) (u0_hor a) 0
    rw [cm_sum] at h0
    simp only [Finset.range_one, Finset.sum_singleton, seriesSmul, u0] at h0
    simp at h0
    rw [hc' n]
    have : c' = c := by rw [← h0, hc' 0, const_zero]
    rw [this]

theorem theta_const (a : Rat) (f : QLaur) (k : Int) :
    (dmodThetaInfty ⟨qPolyConst a⟩ f).coeff k = (k : Rat) * f.coeff k + a * f.coeff (k + 1) := by
  simp [dmodThetaInfty, laurAdd, laurLogDeriv, laurMulPolyInv, laurMulPolyInv.go, laurSmul,
    laurShiftNeg, qPolyConst]

theorem not_regular : ¬ IsRegularAtInfty ⟨qPolyConst 1⟩ := by
  classical
  rintro ⟨f, B, ⟨k0, hk0⟩, hvan⟩
  have hle : f.valBound ≤ k0 := by
    by_contra h; exact hk0 (f.vanishBelow k0 (by omega))
  have hex : ∃ j : Nat, f.coeff (f.valBound + j) ≠ 0 :=
    ⟨(k0 - f.valBound).toNat, by rwa [show f.valBound + ((k0 - f.valBound).toNat : Int) = k0 by
      omega]⟩
  set v := f.valBound + (Nat.find hex : Int) with hvdef
  have hv : f.coeff v ≠ 0 := Nat.find_spec hex
  have hbelow : ∀ i < v, f.coeff i = 0 := by
    intro i hi
    by_cases hb : i < f.valBound
    · exact f.vanishBelow i hb
    · have := Nat.find_min hex (m := (i - f.valBound).toNat) (by omega)
      push Not at this
      rwa [show f.valBound + ((i - f.valBound).toNat : Int) = i by omega] at this
  have claim : ∀ m : Nat, (iterateTheta ⟨qPolyConst 1⟩ m f).coeff (v - m) = f.coeff v ∧
      ∀ i < v - m, (iterateTheta ⟨qPolyConst 1⟩ m f).coeff i = 0 := by
    intro m
    induction m with
    | zero => simpa [iterateTheta] using hbelow
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      simp only [iterateTheta]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [theta_const, ih2 _ (by push_cast; omega),
          show v - ((m + 1 : Nat) : Int) + 1 = v - m by push_cast; ring, ih1]
        ring
      · rw [theta_const, ih2 _ (by push_cast at hi; omega), ih2 _ (by push_cast at hi; omega)]
        ring
  obtain ⟨c1, -⟩ := claim (v - B + 1).toNat
  have := hvan (v - B + 1).toNat (v - (v - B + 1).toNat) (by omega)
  rw [this] at c1
  exact hv c1.symm

theorem regular0 : IsRegularAtInfty ⟨qPolyConst 0⟩ := by
  refine ⟨⟨fun k => if k = 0 then 1 else 0, 0, fun k hk => by simp; omega⟩, 0, ⟨0, by simp⟩, ?_⟩
  intro m
  induction m with
  | zero => intro k hk; simp [iterateTheta]; omega
  | succ m ih =>
    intro k hk
    simp only [iterateTheta]
    rw [theta_const, ih k hk]
    ring

end OMA.Sol143542

open OMA.Sol143542 in
/-- Coefficients map to power series (Leibniz rule gives the commutator formula); for constant
connections a the de Rham conditions are solved explicitly (horizontal sections a^n/n!), and the
Laurent operator theta = w d/dw + a w^-1 raises pole order by one when a = 1 but not when a = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_143542.main :=
  ⟨⟨⟨OMA.S_mo_143542.qPolyConst 1⟩, iso_const 1, not_regular⟩,
    ⟨⟨OMA.S_mo_143542.qPolyConst 0⟩, iso_const 0, regular0⟩, part3, alg_iff,
    fun q => ⟨antideriv q, antideriv_spec q⟩⟩
