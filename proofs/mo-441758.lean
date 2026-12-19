import OMAStatements.S_mo_441758
import Mathlib
namespace OMA.P_mo_441758
open Polynomial OMA.S_mo_441758

variable {K : Type} [Field K]

noncomputable def embL (a : K[X]) : node K := ⟨(a, C (a.coeff 0)), by
  change a.coeff 0 = (C (a.coeff 0)).coeff 0
  simp⟩
noncomputable def embR (a : K[X]) : node K := ⟨(C (a.coeff 0), a), by
  change (C (a.coeff 0)).coeff 0 = a.coeff 0
  simp⟩

theorem van (n : ℕ) : ∀ (D : node K → node K), D 0 = 0 → orderLE n D →
    ∀ a z : node K, a * z = 0 → a ^ (n + 1) * D z = 0 := by
  induction n with
  | zero =>
    intro D h0 hD a z haz
    rw [pow_one, ← hD, haz, h0]
  | succ n ih =>
    intro D h0 hD a z haz
    have := ih (fun x => D (a * x) - a * D x) (by simp [h0]) (hD a) a z haz
    rw [haz, h0] at this
    calc a ^ (n + 1 + 1) * D z = -(a ^ (n + 1) * (0 - a * D z)) := by ring
      _ = 0 := by rw [this, neg_zero]

theorem toL (n : ℕ) : ∀ (D : node K → node K) (Lf : K[X] → K[X]), orderLE n D →
    (∀ x, left K (D x) = Lf (left K x)) → orderLE n Lf := by
  induction n with
  | zero =>
    intro D Lf hD hL a x
    calc Lf (a * x) = left K (D (embL a * embL x)) := (hL (embL a * embL x)).symm
      _ = left K (embL a * D (embL x)) := congrArg _ (hD _ _)
      _ = a * left K (D (embL x)) := rfl
      _ = a * Lf x := by rw [hL]; rfl
  | succ n ih =>
    intro D Lf hD hL a
    exact ih (fun x => D (embL a * x) - embL a * D x) (fun x => Lf (a * x) - a * Lf x) (hD (embL a))
      (fun x => by
        show left K (D (embL a * x)) - a * left K (D x) = _
        rw [hL, hL]; rfl)

theorem toR (n : ℕ) : ∀ (D : node K → node K) (Rf : K[X] → K[X]), orderLE n D →
    (∀ x, right K (D x) = Rf (right K x)) → orderLE n Rf := by
  induction n with
  | zero =>
    intro D Rf hD hR a x
    calc Rf (a * x) = right K (D (embR a * embR x)) := (hR (embR a * embR x)).symm
      _ = right K (embR a * D (embR x)) := congrArg _ (hD _ _)
      _ = a * right K (D (embR x)) := rfl
      _ = a * Rf x := by rw [hR]; rfl
  | succ n ih =>
    intro D Rf hD hR a
    exact ih (fun x => D (embR a * x) - embR a * D x) (fun x => Rf (a * x) - a * Rf x) (hD (embR a))
      (fun x => by
        show right K (D (embR a * x)) - a * right K (D x) = _
        rw [hR, hR]; rfl)

theorem toD (n : ℕ) : ∀ (D : node K → node K) (Lf Rf : K[X] → K[X]), orderLE n Lf → orderLE n Rf →
    (∀ x, left K (D x) = Lf (left K x) ∧ right K (D x) = Rf (right K x)) → orderLE n D := by
  induction n with
  | zero =>
    intro D Lf Rf hL hR h a x
    apply Subtype.ext
    apply Prod.ext
    · show left K (D (a * x)) = left K a * left K (D x)
      rw [(h _).1, (h x).1]; exact hL _ _
    · show right K (D (a * x)) = right K a * right K (D x)
      rw [(h _).2, (h x).2]; exact hR _ _
  | succ n ih =>
    intro D Lf Rf hL hR h a
    exact ih _ (fun x => Lf (left K a * x) - left K a * Lf x)
      (fun x => Rf (right K a * x) - right K a * Rf x) (hL (left K a)) (hR (right K a))
      (fun x => ⟨by
        show left K (D (a * x)) - left K a * left K (D x) = _
        rw [(h _).1, (h x).1]; rfl, by
        show right K (D (a * x)) - right K a * right K (D x) = _
        rw [(h _).2, (h x).2]; rfl⟩)

noncomputable def embLl : K[X] →ₗ[K] node K where
  toFun := embL
  map_add' x y := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · show C ((x + y).coeff 0) = C (x.coeff 0) + C (y.coeff 0)
      rw [coeff_add, C_add]
  map_smul' r x := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · show C ((r • x).coeff 0) = r • C (x.coeff 0)
      rw [coeff_smul, smul_eq_C_mul, ← C_mul, smul_eq_mul]

noncomputable def embRl : K[X] →ₗ[K] node K where
  toFun := embR
  map_add' x y := by
    apply Subtype.ext; apply Prod.ext
    · show C ((x + y).coeff 0) = C (x.coeff 0) + C (y.coeff 0)
      rw [coeff_add, C_add]
    · rfl
  map_smul' r x := by
    apply Subtype.ext; apply Prod.ext
    · show C ((r • x).coeff 0) = r • C (x.coeff 0)
      rw [coeff_smul, smul_eq_C_mul, ← C_mul, smul_eq_mul]
    · rfl

noncomputable def projL : node K →ₗ[K] K[X] := (LinearMap.fst K K[X] K[X]).comp (node K).val.toLinearMap
noncomputable def projR : node K →ₗ[K] K[X] := (LinearMap.snd K K[X] K[X]).comp (node K).val.toLinearMap

theorem part1 (n : ℕ) (D : node K →ₗ[K] node K) (hD : orderLE n D) :
    ∃ L R : K[X] →ₗ[K] K[X], acts K D L R ∧ orderLE n L ∧ orderLE n R ∧
      (∀ x y : K[X], x.coeff 0 = y.coeff 0 → (L x).coeff 0 = (R y).coeff 0) := by
  have hvL : ∀ z : node K, left K z = 0 → left K (D z) = 0 := by
    intro z hz
    let a : node K := ⟨(X, 0), by change (X : K[X]).coeff 0 = (0 : K[X]).coeff 0; simp⟩
    have haz : a * z = 0 := by
      apply Subtype.ext; apply Prod.ext
      · show X * left K z = 0; rw [hz, mul_zero]
      · show 0 * right K z = 0; rw [zero_mul]
    have := congrArg (left K) (van n D (map_zero D) hD a z haz)
    have e : left K (a ^ (n + 1) * D z) = X ^ (n + 1) * left K (D z) := by
      simp [a, left]
    rw [e] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ X_ne_zero)
  have hvR : ∀ z : node K, right K z = 0 → right K (D z) = 0 := by
    intro z hz
    let a : node K := ⟨(0, X), by change (0 : K[X]).coeff 0 = (X : K[X]).coeff 0; simp⟩
    have haz : a * z = 0 := by
      apply Subtype.ext; apply Prod.ext
      · show 0 * left K z = 0; rw [zero_mul]
      · show X * right K z = 0; rw [hz, mul_zero]
    have := congrArg (right K) (van n D (map_zero D) hD a z haz)
    have e : right K (a ^ (n + 1) * D z) = X ^ (n + 1) * right K (D z) := by
      simp [a, right]
    rw [e] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ X_ne_zero)
  let L : K[X] →ₗ[K] K[X] := projL.comp (D.comp embLl)
  let R : K[X] →ₗ[K] K[X] := projR.comp (D.comp embRl)
  have hact : acts K D L R := by
    intro x
    constructor
    · have h := hvL (x - embL (left K x)) (by show left K x - left K x = 0; rw [sub_self])
      rw [map_sub] at h
      exact sub_eq_zero.mp h
    · have h := hvR (x - embR (right K x)) (by show right K x - right K x = 0; rw [sub_self])
      rw [map_sub] at h
      exact sub_eq_zero.mp h
  refine ⟨L, R, hact, toL n D L hD (fun x => (hact x).1), toR n D R hD (fun x => (hact x).2),
    fun x y hxy => ?_⟩
  let z : node K := ⟨(x, y), hxy⟩
  have hz := (D z).2
  change (left K (D z)).coeff 0 = (right K (D z)).coeff 0 at hz
  rw [(hact z).1, (hact z).2] at hz
  exact hz
end OMA.P_mo_441758

open Polynomial OMA.S_mo_441758 in
/-- An order-n operator D on the node kills (0,y) in the left slot since (X,0)^(n+1)·D(0,y) = 0, so it acts componentwise by L, R (order ≤ n by induction through lifted commutators); conversely componentwise L, R glue to a unique D. -/
theorem OMA.solution : type_of% @OMA.S_mo_441758.main := by
  intro K _ n
  refine ⟨fun D hD => OMA.P_mo_441758.part1 n D hD, fun L R hL hR hc => ?_⟩
  let D : node K →ₗ[K] node K :=
    { toFun := fun x => ⟨(L (left K x), R (right K x)), hc _ _ x.2⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply Prod.ext
        · exact map_add L _ _
        · exact map_add R _ _
      map_smul' := fun r x => by
        apply Subtype.ext; apply Prod.ext
        · exact map_smul L _ _
        · exact map_smul R _ _ }
  refine ⟨D, ⟨fun x => ⟨rfl, rfl⟩, OMA.P_mo_441758.toD n D L R hL hR (fun x => ⟨rfl, rfl⟩)⟩, ?_⟩
  rintro D' ⟨hD', -⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · exact (hD' x).1
  · exact (hD' x).2
