import OMAStatements.S_mo_333389
import Mathlib.Tactic

namespace OMA.P_mo_333389
open OMA.S_mo_333389

theorem fs_zero (D : IntDomain) (f : Nat → D.carrier) :
    ∀ n, (∀ i, i < n → f i = D.zero) → finSum D f n = D.zero := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    show D.add (finSum D f m) (f m) = D.zero
    rw [ih (fun i hi => h i (by omega)), h m (by omega), D.zero_add]

theorem fs_single (D : IntDomain) (f : Nat → D.carrier) (j : Nat) :
    ∀ n, j < n → (∀ i, i < n → i ≠ j → f i = D.zero) → finSum D f n = f j := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hj h
    show D.add (finSum D f m) (f m) = f j
    by_cases hjm : j = m
    · subst hjm
      rw [fs_zero D f j (fun i hi => h i (by omega) (by omega)), D.zero_add]
    · rw [ih (by omega) (fun i hi hij => h i (by omega) hij), h m (by omega) (fun e => hjm e.symm),
        D.add_zero]

theorem constMul_coeff (D : IntDomain) (a : D.carrier) (p : Poly D) (k : Nat) :
    (polyMul D (polyConst D a) p).coeff k = D.mul a (p.coeff k) := by
  show finSum D _ (k + 1) = _
  rw [fs_single D _ 0 (k + 1) (by omega)]
  · rfl
  · intro i _ hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact D.zero_mul _

theorem polyPow_const (D : IntDomain) (r : D.carrier) (n : Nat) :
    PolyEq (polyPow D (polyConst D r) n) (polyConst D (domPow D r n)) := by
  induction n with
  | zero => intro i; rfl
  | succ m ih =>
    intro k
    show (polyMul D (polyConst D r) (polyPow D (polyConst D r) m)).coeff k = _
    rw [constMul_coeff, ih k]
    cases k with
    | zero => rfl
    | succ k => exact D.mul_zero _

theorem unit_const (D : IntDomain) (u : Poly D) (hu : IsPolyUnit D u) :
    u.coeff 0 ≠ D.zero ∧ ∀ i : Nat, 0 < i → u.coeff i = D.zero := by
  obtain ⟨v, hv⟩ := hu
  have h0 : D.mul (u.coeff 0) (v.coeff 0) = D.one := by
    have := hv 0
    change D.add D.zero (D.mul (u.coeff 0) (v.coeff (0 - 0))) = D.one at this
    rwa [D.zero_add] at this
  have hu0 : u.coeff 0 ≠ D.zero := by
    intro h; rw [h, D.zero_mul] at h0; exact D.one_ne_zero h0.symm
  have hv0 : v.coeff 0 ≠ D.zero := by
    intro h; rw [h, D.mul_zero] at h0; exact D.one_ne_zero h0.symm
  refine ⟨hu0, ?_⟩
  classical
  have exu : ∃ m, ∀ i, m < i → u.coeff i = D.zero := ⟨u.bound, u.coeff_gt⟩
  have exv : ∃ m, ∀ i, m < i → v.coeff i = D.zero := ⟨v.bound, v.coeff_gt⟩
  set a := Nat.find exu with ha
  set b := Nat.find exv with hb
  have haspec := Nat.find_spec exu
  have hbspec := Nat.find_spec exv
  rw [← ha] at haspec
  rw [← hb] at hbspec
  suffices a = 0 by
    intro i hi; exact haspec i (by omega)
  by_contra hne
  have hua : u.coeff a ≠ D.zero := by
    intro h
    have := Nat.find_min exu (m := a - 1) (by omega)
    apply this
    intro i hi
    by_cases hia : i = a
    · rw [hia]; exact h
    · exact haspec i (by omega)
  have hvb : v.coeff b ≠ D.zero := by
    by_cases hb0 : b = 0
    · rw [hb0]; exact hv0
    intro h
    have := Nat.find_min exv (m := b - 1) (by omega)
    apply this
    intro i hi
    by_cases hib : i = b
    · rw [hib]; exact h
    · exact hbspec i (by omega)
  have hc := hv (a + b)
  change finSum D (fun i => D.mul (u.coeff i) (v.coeff (a + b - i))) (a + b + 1) =
    (polyConst D D.one).coeff (a + b) at hc
  rw [fs_single D _ a (a + b + 1) (by omega)] at hc
  · obtain ⟨k, hk⟩ : ∃ k, a + b = k + 1 := ⟨a + b - 1, by omega⟩
    rw [hk] at hc
    change D.mul (u.coeff a) (v.coeff (k + 1 - a)) = D.zero at hc
    have : k + 1 - a = b := by omega
    rw [this] at hc
    rcases D.mul_eq_zero _ _ hc with h | h
    · exact hua h
    · exact hvb h
  · intro i _ hia
    rcases Nat.lt_or_gt_of_ne hia with h | h
    · rw [hbspec (a + b - i) (by omega), D.mul_zero]
    · rw [haspec i h, D.zero_mul]

theorem grp_cancel (G : Grp) (a x y : G.carrier) (h : G.mul a x = G.mul a y) : x = y := by
  have : G.mul (G.inv a) (G.mul a x) = G.mul (G.inv a) (G.mul a y) := by rw [h]
  rwa [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at this

theorem deg_pow (L : Grp) (degL : GradedUnitGrp L) (v : L.carrier) (n : Nat) :
    degL.deg (grpPow L v n) = n * degL.deg v := by
  induction n with
  | zero => simp [grpPow, degL.deg_one]
  | succ m ih =>
    show degL.deg (L.mul v (grpPow L v m)) = _
    rw [degL.deg_mul, ih]; push_cast; ring

end OMA.P_mo_333389

open OMA.S_mo_333389 OMA.P_mo_333389 in
/-- Elementary: lifting/cancellation in groups, exactness argument, top-coefficient argument for
units of D[t] (units are constants), constant n-th roots, and degree n*deg v = 1 impossible. -/
theorem OMA.solution : type_of% @OMA.S_mo_333389.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G H Q X P f
    refine ⟨⟨fun ⟨fl, h⟩ => ⟨fun x => ⟨fl x, h x⟩⟩, fun ⟨s⟩ => ⟨fun x => (s x).1, fun x => (s x).2⟩⟩, ?_⟩
    intro f1 f2 h1 h2 x
    obtain ⟨h, hh⟩ := (P.pi_eq_iff _ _).1 ((h1 x).trans (h2 x).symm)
    refine ⟨h, hh, fun h' hh' => P.incl_inj _ _ (grp_cancel G (f1 x) _ _ (hh'.trans hh.symm))⟩
  · intro A B C E hA hC b
    obtain ⟨a, ha⟩ := E.exact b (hC _)
    rw [← ha, hA a, E.iota_pt]
  · exact unit_const
  · intro D n hinv hroot u hu
    obtain ⟨hu0, hui⟩ := unit_const D u hu
    obtain ⟨r, hr⟩ := hroot _ hu0
    cases n with
    | zero =>
      refine ⟨polyConst D D.one, ⟨polyConst D D.one, ?_⟩, ?_⟩
      · intro k; rw [constMul_coeff, D.one_mul]
      · intro k
        cases k with
        | zero => exact hr
        | succ k => exact (hui _ (by omega)).symm
    | succ m =>
      have hr0 : r ≠ D.zero := by
        intro h; apply hu0; rw [← hr, h]; exact D.zero_mul _
      obtain ⟨ri, hri⟩ := hinv r hr0
      refine ⟨polyConst D r, ⟨polyConst D ri, ?_⟩, ?_⟩
      · intro k; rw [constMul_coeff]
        cases k with
        | zero => exact hri
        | succ k => exact D.mul_zero _
      · intro k
        rw [polyPow_const D r (m + 1) k]
        cases k with
        | zero => exact hr
        | succ k => exact (hui _ (by omega)).symm
  · intro L degL t ht n hn ⟨v, hv⟩
    have := deg_pow L degL v n
    rw [hv, ht] at this
    have h2 : (2 : Int) ≤ n := by exact_mod_cast hn
    rcases le_or_gt (degL.deg v) 0 with h | h
    · nlinarith
    · nlinarith
