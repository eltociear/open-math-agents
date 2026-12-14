import OMAStatements.S_mo_488827
import Mathlib.Tactic

namespace OMA.P_mo_488827
open OMA.S_mo_488827

theorem gl2_ext {k : Type*} [CommRing k] (g h : GL2 k) (e : g.mat = h.mat) : g = h := by
  obtain ⟨gm, gi, gp⟩ := g
  obtain ⟨hm, hi, hp⟩ := h
  simp only at e
  subst e
  have : gi = hi := by
    calc gi = gi * (gm.det * hi) := by rw [hp, mul_one]
      _ = (gm.det * gi) * hi := by ring
      _ = hi := by rw [gp, one_mul]
  subst this; rfl

section
variable {R : Type*} [CommRing R] (A : CoordDiffAlg R)

theorem der_zero (i : Fin 4) : A.der i 0 = 0 := by
  have h := A.der_add i 0 0
  rw [add_zero] at h
  linear_combination -h

theorem der_one (i : Fin 4) : A.der i 1 = 0 := by
  have h := A.der_mul i 1 1
  rw [mul_one] at h
  linear_combination -h

theorem der_neg (i : Fin 4) (f : R) : A.der i (-f) = -A.der i f := by
  have h := A.der_add i f (-f)
  rw [add_neg_cancel, der_zero] at h
  linear_combination -h

theorem der_sub (i : Fin 4) (f g : R) : A.der i (f - g) = A.der i f - A.der i g := by
  rw [sub_eq_add_neg, A.der_add, der_neg]; ring

theorem der_two (i : Fin 4) : A.der i 2 = 0 := by
  have h : (2 : R) = 1 + 1 := by norm_num
  rw [h, A.der_add, der_one]; ring

theorem skl_skew (f h : R) : sklyaninBracket A f h = -sklyaninBracket A h f := by
  unfold sklyaninBracket; ring

theorem skl_leib (f g h : R) : sklyaninBracket A f (g * h) =
    sklyaninBracket A f g * h + g * sklyaninBracket A f h := by
  unfold sklyaninBracket
  simp only [A.der_mul]
  ring

set_option maxHeartbeats 4000000 in
theorem skl_jac (f g h : R) : sklyaninBracket A f (sklyaninBracket A g h) +
    sklyaninBracket A g (sklyaninBracket A h f) +
    sklyaninBracket A h (sklyaninBracket A f g) = 0 := by
  have c10 : ∀ x, A.der 1 (A.der 0 x) = A.der 0 (A.der 1 x) := fun x => A.der_comm 1 0 x
  have c20 : ∀ x, A.der 2 (A.der 0 x) = A.der 0 (A.der 2 x) := fun x => A.der_comm 2 0 x
  have c30 : ∀ x, A.der 3 (A.der 0 x) = A.der 0 (A.der 3 x) := fun x => A.der_comm 3 0 x
  have c21 : ∀ x, A.der 2 (A.der 1 x) = A.der 1 (A.der 2 x) := fun x => A.der_comm 2 1 x
  have c31 : ∀ x, A.der 3 (A.der 1 x) = A.der 1 (A.der 3 x) := fun x => A.der_comm 3 1 x
  have c32 : ∀ x, A.der 3 (A.der 2 x) = A.der 2 (A.der 3 x) := fun x => A.der_comm 3 2 x
  unfold sklyaninBracket
  simp only [A.der_add, A.der_mul, der_sub, der_neg, der_two, A.der_coord, c10, c20, c30, c21, c31,
    c32]
  simp
  ring

end

set_option maxHeartbeats 4000000 in
theorem mult {k : Type*} [CommRing k] (g h : Mat2 k) (i j : Fin 4) :
    sum4 (fun p => sum4 (fun q =>
        mulJacL h i p * mulJacL h j q * sklyaninPi g p q +
        mulJacR g i p * mulJacR g j q * sklyaninPi h p q)) =
      sklyaninPi (g.mul h) i j := by
  obtain ⟨a, b, c, d⟩ := g
  obtain ⟨a', b', c', d'⟩ := h
  fin_cases i <;> fin_cases j <;>
    simp [sum4, mulJacL, mulJacR, sklyaninPi, Mat2.mul] <;> ring

theorem lin {k : Type*} [CommRing k] (u : DbPlus k) (i j : Fin 4) :
    sklyaninLinAtId u.toMat2 i j = cobracketOnMat2 u i j := by
  obtain ⟨a, b, c, d⟩ := u
  fin_cases i <;> fin_cases j <;>
    simp [sklyaninLinAtId, cobracketOnMat2, DbPlus.cobracket, DbPlus.toMat2] <;> ring

set_option maxHeartbeats 4000000 in
theorem cocyc {k : Type*} [CommRing k] : ∀ (u v : DbPlus k) (i j : Fin 4),
        (u.bracket v).cobracket i j =
          DbPlus.adTensor u v.cobracket i j - DbPlus.adTensor v u.cobracket i j := by
  intro u v i j; cases u; cases v
  fin_cases i <;> fin_cases j <;>
    simp [DbPlus.cobracket, DbPlus.adTensor, sum4, DbPlus.bracket, DbPlus.basis,
      DbPlus.coord] <;> ring

end OMA.P_mo_488827

open OMA.S_mo_488827 OMA.P_mo_488827 in
set_option maxHeartbeats 1000000 in
/-- Direct componentwise verification by ring; Jacobi for the Sklyanin bracket via Leibniz expansion and commuting partials; Gauss factorization explicit. -/
theorem OMA.solution : type_of% @OMA.S_mo_488827.main := by
  refine ⟨fun k _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun k _ => ⟨?_, ?_, ?_⟩, fun R _ A f g h => ?_,
    fun k _ g h i j => ?_, fun k _ u i j => ?_, fun k _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u v; cases u; cases v
    simp only [DbPlus.bracket, DbPlus.neg, DbPlus.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro u v w; cases u; cases v; cases w
    simp only [DbPlus.bracket, DbPlus.add, DbPlus.zero, DbPlus.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro u v w; cases u; cases v; cases w
    simp only [DbPlus.bracket, DbPlus.pairing]
    refine ⟨?_, ?_⟩ <;> ring
  · exact cocyc
  · intro u v; cases u; cases v
    simp only [DbPlus.bracket, DbPlus.toMat2, Mat2.bracket, Mat2.mul, Mat2.trace, DbPlus.pairing,
      Mat2.mk.injEq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> ring
  · intro ti ht
    refine ⟨fun u => ?_, fun X => ?_⟩
    · obtain ⟨a, b, c, d⟩ := u
      simp only [DbPlus.ofMat2, DbPlus.toMat2, DbPlus.mk.injEq]
      exact ⟨by linear_combination a * ht, by linear_combination b * ht, by ring, trivial⟩
    · obtain ⟨a, b, c, d⟩ := X
      simp only [DbPlus.ofMat2, DbPlus.toMat2, Mat2.mk.injEq]
      exact ⟨by linear_combination a * ht, by linear_combination b * ht, trivial, by ring⟩
  · intro g h l
    apply gl2_ext
    simp only [GL2.mul, Mat2.mul, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro g
    obtain ⟨⟨a, b, c, d⟩, di, h⟩ := g
    constructor <;> apply gl2_ext <;>
      simp [GL2.mul, GL2.one, Mat2.mul, Mat2.one]
  · intro g
    obtain ⟨⟨a, b, c, d⟩, di, h⟩ := g
    simp only [Mat2.det] at h
    constructor <;> apply gl2_ext <;>
      simp only [GL2.mul, GL2.inv, GL2.one, Mat2.mul, Mat2.one, Mat2.mk.injEq]
    · exact ⟨by linear_combination h, by ring, by ring, by linear_combination h⟩
    · exact ⟨by linear_combination h, by ring, by ring, by linear_combination h⟩
  · exact ⟨skl_skew A f h, skl_leib A f g h, skl_jac A f g h⟩
  · exact mult g h i j
  · exact lin u i j
  · intro g h hc hd hc' hd'
    have e := g.det_mul_inv
    simp only [Mat2.det, hc, hd] at e
    simp only [GL2.mul, GL2.inv, Mat2.mul, hc, hd, hc', hd']
    refine ⟨by ring, by ring, by ring, by linear_combination e⟩
  · intro g h ha hb ha' hb'
    have e := g.det_mul_inv
    simp only [Mat2.det, ha, hb] at e
    simp only [GL2.mul, GL2.inv, Mat2.mul, ha, hb, ha', hb']
    refine ⟨by ring, by ring, by linear_combination e, by ring⟩
  · intro g i j
    constructor
    · intro hc hd hij
      fin_cases i <;> fin_cases j <;> simp_all [sklyaninPi]
    · intro ha hb hij
      fin_cases i <;> fin_cases j <;> simp_all [sklyaninPi]
  · intro g dInv hd
    obtain ⟨⟨a, b, c, d⟩, di, h⟩ := g
    simp only [Mat2.det] at h
    simp only at hd
    refine ⟨⟨⟨a - b * dInv * c, b * dInv, 0, 1⟩, d * di, ?_⟩, ⟨⟨1, 0, c, d⟩, dInv, ?_⟩,
      rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [Mat2.det]; linear_combination h - b * c * di * hd
    · simp only [Mat2.det]; linear_combination hd
    · apply gl2_ext
      simp only [GL2.mul, Mat2.mul, Mat2.mk.injEq]
      exact ⟨by ring, by linear_combination b * hd, by ring, by ring⟩
    · intro p m hpc hpd hma hmb hpm
      obtain ⟨⟨pa, pb, pc, pd⟩, pi, hp⟩ := p
      obtain ⟨⟨ma, mb, mc, md⟩, mi, hm⟩ := m
      simp only at hpc hpd hma hmb
      subst hpc hpd hma hmb
      have e := congrArg GL2.mat hpm
      simp only [GL2.mul, Mat2.mul, Mat2.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      have hmc : mc = c := by linear_combination e3
      have hmd : md = d := by linear_combination e4
      have hpb : pb = b * dInv := by
        linear_combination dInv * e2 - dInv * pb * e4 - pb * hd
      have hpa : pa = a - b * dInv * c := by
        linear_combination e1 - mc * hpb - b * dInv * e3
      constructor
      · apply gl2_ext
        show Mat2.mk pa pb 0 1 = Mat2.mk _ _ 0 1
        rw [hpa, hpb]
      · apply gl2_ext
        show Mat2.mk 1 0 mc md = Mat2.mk 1 0 c d
        rw [hmc, hmd]
