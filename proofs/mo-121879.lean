import OMAStatements.S_mo_121879
import Mathlib

namespace OMA.P_mo_121879
open OMA.S_mo_121879

lemma line_M {F V : Type} [Field F] [AddCommGroup V] [Module F V] (z : F)
    (hz : z^2 + z + 1 = 0) (p : V × V) (h : line z p) : line z (M p) := by
  obtain ⟨x, y⟩ := p
  simp only [line, M] at h ⊢
  subst h
  have hzz : z * z = -z - 1 := by linear_combination hz
  have key : z • z • x = -(z • x) - x := by
    rw [smul_smul, hzz, sub_smul, neg_smul, one_smul]
  simp only [smul_neg, neg_neg, key]
  abel

end OMA.P_mo_121879

open OMA.S_mo_121879 in
/-- M has order 3; idempotent rational matrices of the given shape have c(2a-c)=c and 3a²-3a+1≠0 forces c=0; the line p.2 = -z p.1 is a proper subspace stable under T and M because 1+z+z² = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_121879.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    simp only [M, Prod.mk.injEq]
    constructor <;> ring
  · intro a b c d h1 h2 h3 h4 e1 e2 e3 e4
    have hb : b = -c := h1
    have hd : d = a - c := h3
    subst hb hd
    have hc : c = 0 := by
      by_contra hc
      have : 2*a - c = 1 := by
        have : c * (2*a - c - 1) = 0 := by linear_combination -e2
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hc
        · linarith
      have hc' : c = 2*a - 1 := by linarith
      subst hc'
      nlinarith [sq_nonneg (2*a - 1)]
    subst hc
    have : a * (a - 1) = 0 := by linear_combination e1
    rcases mul_eq_zero.mp this with h | h
    · left; subst h; norm_num
    · right; have : a = 1 := by linarith
      subst this; norm_num
  · intro F V _ _ _ _ z hz
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨(v, -(z • v)), rfl, ?_⟩
      intro h
      exact hv (congrArg Prod.fst h)
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨(0, v), ?_⟩
      simp only [line, smul_zero, neg_zero]
      exact hv
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h h'
      simp only [line] at h h' ⊢
      simp only [Prod.fst_add, Prod.snd_add, h, h', smul_add, neg_add]
    · rintro r ⟨x, y⟩ h
      simp only [line] at h ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, h, smul_neg, smul_comm r z]
    · intro T n p h
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id, line] at h ⊢
        rw [h, map_neg, map_smul]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact OMA.P_mo_121879.line_M z hz _ ih
