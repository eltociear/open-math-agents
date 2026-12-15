import OMAStatements.S_mo_337275
import Mathlib
/- CN at a second midpoint forces equality; balls are convex via CN at the centre; product and fixed-set cases reduce to balls; witness is Unit and the two-point discrete space. -/

namespace OMA.P_mo_337275
open OMA.S_mo_337275

theorem qself (X : SqMetricSpace) (x : X.carrier) : X.q x x = 0 := (X.eq_zero_iff x x).mpr rfl

theorem mid_unique {X : SqMetricSpace} {x y m m' : X.carrier} (hcn : CNIneq X x y m m')
    (hm' : IsMidpoint X x y m') : m' = m := by
  unfold CNIneq at hcn
  unfold IsMidpoint at hm'
  have h1 := X.symm m' x
  have h2 := X.nonneg m' m
  have h3 : X.q m' m = 0 := by linarith
  exact (X.eq_zero_iff _ _).mp h3

theorem ball (X : SqMetricSpace) (hX : IsLocallyCAT0 X) (p : X.carrier) :
    ∃ r : Rat, 0 < r ∧
        ∀ x y, X.q p x < r → X.q p y < r →
          ∃ m, X.q p m < r ∧ IsMidpoint X x y m ∧
            (∀ z, X.q p z < r → CNIneq X x y m z) ∧
            (∀ m', X.q p m' < r → IsMidpoint X x y m' → m' = m) := by
  obtain ⟨r, U, hr, hb, hc⟩ := hX p
  refine ⟨r, hr, fun x y hx hy => ?_⟩
  obtain ⟨m, hUm, hmid, hcn⟩ := hc x y (hb x hx) (hb y hy)
  refine ⟨m, ?_, hmid, fun z hz => hcn z (hb z hz), fun m' hm' hmm => mid_unique (hcn m' (hb m' hm')) hmm⟩
  have hp := hcn p (hb p (by rw [qself]; exact hr))
  unfold CNIneq at hp
  have := X.nonneg x y
  linarith

theorem glob_loc (X : SqMetricSpace) (hX : IsCAT0 X) : IsLocallyCAT0 X := by
  intro p
  refine ⟨1, fun _ => True, one_pos, fun _ _ => trivial, fun x y _ _ => ?_⟩
  obtain ⟨m, hm, hcn⟩ := hX x y
  exact ⟨m, trivial, hm, fun z _ => hcn z⟩

theorem p2a (X Y : SqMetricSpace) :
      (∃ _ : X.carrier, True) → (∃ _ : Y.carrier, True) →
      (IsCAT0 (prodSqMetric X Y) ↔ IsCAT0 X ∧ IsCAT0 Y) := by
  rintro ⟨x0, _⟩ ⟨y0, _⟩
  have hq : ∀ a b, (prodSqMetric X Y).q a b = X.q a.1 b.1 + Y.q a.2 b.2 := fun _ _ => rfl
  constructor
  · intro hP
    constructor
    · intro x x'
      obtain ⟨⟨m, my⟩, hmid, hcn⟩ := hP (x, y0) (x', y0)
      have hz := hcn (m, y0)
      simp only [IsMidpoint, CNIneq, prodSqMetric] at hmid hz
      have e1 := X.symm m x
      have e2 := Y.symm my y0
      have n1 := Y.nonneg y0 my
      simp only [qself, add_zero, zero_add] at hmid hz
      have ha : Y.q y0 my = 0 := by linarith
      have hmy : y0 = my := (Y.eq_zero_iff _ _).mp ha
      subst hmy
      simp only [qself, add_zero, zero_add] at hmid
      refine ⟨m, ⟨by linarith, by linarith⟩, fun z => ?_⟩
      have hz2 := hcn (z, y0)
      simp only [CNIneq, prodSqMetric, qself] at hz2
      unfold CNIneq
      linarith
    · intro y y'
      obtain ⟨⟨mx, m⟩, hmid, hcn⟩ := hP (x0, y) (x0, y')
      have hz := hcn (x0, m)
      simp only [IsMidpoint, CNIneq, prodSqMetric] at hmid hz
      have e1 := Y.symm m y
      have e2 := X.symm mx x0
      have n1 := X.nonneg x0 mx
      simp only [qself, add_zero, zero_add] at hmid hz
      have ha : X.q x0 mx = 0 := by linarith
      have hmx : x0 = mx := (X.eq_zero_iff _ _).mp ha
      subst hmx
      simp only [qself, add_zero, zero_add] at hmid
      refine ⟨m, ⟨by linarith, by linarith⟩, fun z => ?_⟩
      have hz2 := hcn (x0, z)
      simp only [CNIneq, prodSqMetric, qself] at hz2
      unfold CNIneq
      linarith
  · rintro ⟨hx, hy⟩ ⟨a1, a2⟩ ⟨b1, b2⟩
    obtain ⟨m1, ⟨h11, h12⟩, c1⟩ := hx a1 b1
    obtain ⟨m2, ⟨h21, h22⟩, c2⟩ := hy a2 b2
    refine ⟨(m1, m2), ⟨?_, ?_⟩, fun ⟨z1, z2⟩ => ?_⟩
    · simp only [prodSqMetric]; linarith
    · simp only [prodSqMetric]; linarith
    · have := c1 z1; have := c2 z2
      unfold CNIneq at *
      simp only [prodSqMetric]; linarith

theorem p2b (X Y : SqMetricSpace) :
      (∃ _ : Y.carrier, True) →
      IsLocallyCAT0 (prodSqMetric X Y) → IsLocallyCAT0 X := by
  rintro ⟨y0, _⟩ hP p
  have hq : ∀ a b, (prodSqMetric X Y).q a b = X.q a.1 b.1 + Y.q a.2 b.2 := fun _ _ => rfl
  obtain ⟨r, hr, hb⟩ := ball _ hP (p, y0)
  refine ⟨r, fun x => X.q p x < r, hr, fun x hx => hx, fun x x' hx hx' => ?_⟩
  have hx2 : (prodSqMetric X Y).q (p, y0) (x, y0) < r := by simp only [prodSqMetric]; simp only [qself]; linarith
  have hx2' : (prodSqMetric X Y).q (p, y0) (x', y0) < r := by simp only [prodSqMetric]; simp only [qself]; linarith
  obtain ⟨⟨m, my⟩, hpm, hmid, hcn, _⟩ := hb _ _ hx2 hx2'
  simp only [prodSqMetric] at hpm
  have n0 := Y.nonneg y0 my
  have hin : (prodSqMetric X Y).q (p, y0) (m, y0) < r := by
    simp only [prodSqMetric]; simp only [qself]; linarith
  have hz := hcn (m, y0) hin
  simp only [IsMidpoint, CNIneq, prodSqMetric] at hmid hz
  have e1 := X.symm m x
  have e2 := Y.symm my y0
  simp only [qself, add_zero, zero_add] at hmid hz
  have ha : Y.q y0 my = 0 := by linarith
  have hmy : y0 = my := (Y.eq_zero_iff _ _).mp ha
  subst hmy
  simp only [qself, add_zero, zero_add] at hmid
  refine ⟨m, by linarith, ⟨by linarith, by linarith⟩, fun z hzr => ?_⟩
  have hz2 := hcn (z, y0) (by simp only [prodSqMetric]; simp only [qself]; linarith)
  simp only [CNIneq, prodSqMetric, qself] at hz2
  unfold CNIneq
  linarith

theorem p2c (X Y : SqMetricSpace) :
      IsLocallyCAT0 X → IsLocallyCAT0 Y → IsLocallyCAT0 (prodSqMetric X Y) := by
  rintro hX hY ⟨p1, p2⟩
  have hq : ∀ a b, (prodSqMetric X Y).q a b = X.q a.1 b.1 + Y.q a.2 b.2 := fun _ _ => rfl
  obtain ⟨r, U, hr, hb, hc⟩ := hX p1
  obtain ⟨s, V, hs, hb', hc'⟩ := hY p2
  refine ⟨min r s, fun a => U a.1 ∧ V a.2, lt_min hr hs, fun ⟨x1, x2⟩ hx => ?_,
    fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => ?_⟩
  · simp only [prodSqMetric] at hx
    have := X.nonneg p1 x1; have := Y.nonneg p2 x2
    have := min_le_left r s; have := min_le_right r s
    exact ⟨hb x1 (by linarith), hb' x2 (by linarith)⟩
  · obtain ⟨m1, hm1, ⟨h11, h12⟩, c1⟩ := hc a1 b1 ha1 hb1
    obtain ⟨m2, hm2, ⟨h21, h22⟩, c2⟩ := hc' a2 b2 ha2 hb2
    refine ⟨(m1, m2), ⟨hm1, hm2⟩, ⟨?_, ?_⟩, fun ⟨z1, z2⟩ ⟨hz1, hz2⟩ => ?_⟩
    · simp only [prodSqMetric]; linarith
    · simp only [prodSqMetric]; linarith
    · have := c1 z1 hz1; have := c2 z2 hz2
      unfold CNIneq at *
      simp only [prodSqMetric]; linarith

def C : SqMetricSpace where
  carrier := Bool
  q := fun a b => if a = b then 0 else 1
  nonneg := by intro a b; split_ifs <;> norm_num
  eq_zero_iff := by intro a b; split_ifs with h <;> simp [h]
  symm := by intro a b; cases a <;> cases b <;> rfl
  quad_tri := by intro a b c; cases a <;> cases b <;> cases c <;> norm_num

def E : SqMetricSpace where
  carrier := Unit
  q := fun _ _ => 0
  nonneg := fun _ _ => le_refl _
  eq_zero_iff := by intro a b; simp
  symm := fun _ _ => rfl
  quad_tri := by intro _ _ _; norm_num

theorem hE : IsCAT0 E := fun _ _ => ⟨(), ⟨by simp [E], by simp [E]⟩, fun _ => by simp [CNIneq, E]⟩

theorem hCl : IsLocallyCAT0 C := by
  intro p
  refine ⟨1, fun x => x = p, one_pos, fun x hx => ?_, fun x y hx hy => ?_⟩
  · revert hx; cases p <;> cases x <;> simp [C]
  · dsimp only at hx hy; subst x; subst y
    refine ⟨p, rfl, ?_, fun z hz => ?_⟩
    · cases p <;> simp [IsMidpoint, C]
    · dsimp only at hz; subst z; cases p <;> simp [CNIneq, C]

theorem hCn : ¬ IsCAT0 C := by
  intro h
  obtain ⟨m, ⟨h1, h2⟩, _⟩ := h true false
  cases m <;> simp [C] at h1 h2 <;> norm_num at h1 h2

end OMA.P_mo_337275

open OMA.S_mo_337275 OMA.P_mo_337275 in
theorem OMA.solution : type_of% @OMA.S_mo_337275.main := by
  refine ⟨?_, glob_loc, ball, p2a, p2b, p2c, ?_, ?_⟩
  · intro X x y m1 m2 hX h1 h2
    obtain ⟨m, _, hcn⟩ := hX x y
    rw [mid_unique (hcn m1) h1, mid_unique (hcn m2) h2]
  · intro W σ hW hσ ⟨p, hp⟩
    obtain ⟨r, hr, hb⟩ := ball W hW p
    refine ⟨r, fun x => W.q p x.val < r, hr, fun x hx => hx, fun ⟨x, hx⟩ ⟨y, hy⟩ hxr hyr => ?_⟩
    obtain ⟨m, hpm, hmid, hcn, huniq⟩ := hb x y hxr hyr
    have hσm : σ m = m := by
      apply huniq
      · have := hσ p m; rw [hp] at this; rw [this]; exact hpm
      · unfold IsMidpoint at *
        have h1 := hσ x m; have h2 := hσ m y
        rw [hx] at h1; rw [hy] at h2
        rw [h1, h2]; exact hmid
    exact ⟨⟨m, hσm⟩, hpm, hmid, fun z hz => hcn z.val hz⟩
  · refine ⟨E, C, ⟨(), trivial⟩, ⟨true, trivial⟩, hE, hCl, hCn, p2c _ _ (glob_loc _ hE) hCl, ?_⟩
    intro h
    exact hCn ((p2a E C ⟨(), trivial⟩ ⟨true, trivial⟩).mp h).2
