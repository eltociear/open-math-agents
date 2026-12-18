import OMAStatements.S_mo_251180
import Mathlib

namespace OMA.P_mo_251180
open OMA.S_mo_251180

variable {K : Type} (R : CommRingData K)

theorem mul_zero' (a : K) : R.mul a R.zero = R.zero := by rw [R.mul_comm]; exact R.zero_mul a

theorem right_distrib' (a b c : K) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

/-- Commutative ring structure induced by the data. -/
def toRing : CommRing K where
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  sub := fun a b => R.add a (R.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  npow := @npowRec K ⟨R.one⟩ ⟨R.mul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  nsmul := @nsmulRec K ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec K ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec K ⟨R.zero⟩ ⟨R.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := right_distrib' R
  zero_mul := R.zero_mul
  mul_zero := mul_zero' R

theorem part1 {N m : Nat} (gens : Fin m → Fin N → K) (normal : Fin N → Bool)
    (G : GroebnerNF R gens normal) :
       (∀ c : Fin N → K,
         InOrtho R gens c ↔ ∀ v : Fin N → K, InSpan R gens v → dot R v c = R.zero) ∧
       (∀ t : Fin N, normal t = true → InOrtho R gens (coPBW R G t)) ∧
       (∀ t s : Fin N, normal t = true → normal s = true →
         coPBW R G t s = if s = t then R.one else R.zero) ∧
       (∀ c : Fin N → K, InOrtho R gens c →
         ∀ u : Fin N, c u = coPBWExpand R G c u) ∧
       (∀ coeffs : Fin N → K,
         (∀ i : Fin N, normal i = false → coeffs i = R.zero) →
         (∀ u : Fin N, coPBWExpand R G coeffs u = R.zero) →
         ∀ t : Fin N, normal t = true → coeffs t = R.zero) ∧
       (∀ a : Fin N → K, (∀ i : Fin N, normal i = false → a i = R.zero) →
         InOrtho R gens (coPBWExpand R G a) ∧
         ∀ i : Fin N, (if normal i then coPBWExpand R G a i else R.zero) = a i) := by
  classical
  letI := toRing R
  have hfs : ∀ {n : ℕ} (f : Fin n → K), finSum R f = ∑ i, f i := by
    intro n
    induction n with
    | zero => intro f; rfl
    | succ n ih => intro f; rw [Fin.sum_univ_succ, ← ih]; rfl
  have hmul : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
  have hzero : R.zero = 0 := rfl
  have hone : R.one = 1 := rfl
  have hsub : ∀ {n : ℕ} (u v : Fin n → K) i, vecSub R u v i = u i - v i := fun _ _ _ => rfl
  have hbv : ∀ (t i : Fin N), basisVec R t i = if i = t then 1 else 0 := fun _ _ => rfl
  -- linearity of nf over finite sums
  have hnf0 : ∀ i, G.nf (fun _ => 0) i = 0 := by
    intro i
    have := G.nf_smul 0 (fun _ => 0) i
    simp only [hmul, zero_mul] at this
    exact this
  have hnfsum : ∀ (s : Finset (Fin N)) (a : Fin N → K) (u : Fin N → Fin N → K) i,
      G.nf (fun k => ∑ j ∈ s, a j * u j k) i = ∑ j ∈ s, a j * G.nf (u j) i := by
    intro s a u i
    induction s using Finset.induction_on with
    | empty => simpa using hnf0 i
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [← ih]
      have h1 := G.nf_add (fun k => a j * u j k) (fun k => ∑ j ∈ s, a j * u j k) i
      have h2 := G.nf_smul (a j) (u j) i
      rw [show a j * G.nf (u j) i = G.nf (fun k => a j * u j k) i from h2.symm]
      exact h1
  have hdecomp : ∀ v : Fin N → K, v = fun k => ∑ j, v j * basisVec R j k := by
    intro v; funext k; simp [hbv]
  -- orthogonality to the span
  have hortho : ∀ c, InOrtho R gens c ↔ ∀ j, ∑ i, gens j i * c i = 0 := by
    intro c; simp only [InOrtho, dot, hfs, hmul, hzero]
  have hspan : ∀ c, InOrtho R gens c → ∀ (v : Fin N → K) (co : Fin m → K), (∀ i, v i = ∑ j, co j * gens j i) →
      ∑ i, v i * c i = 0 := by
    intro c hc v co hv
    rw [hortho] at hc
    simp only [hv, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hc, mul_zero, Finset.sum_const_zero]
  have hA : ∀ c, InOrtho R gens c ↔ ∀ v, InSpan R gens v → dot R v c = R.zero := by
    intro c
    constructor
    · rintro hc v ⟨co, hco⟩
      simp only [dot, hfs, hmul, hzero]
      exact hspan c hc v co (by simpa only [hfs, hmul] using hco)
    · intro h
      rw [hortho]
      intro j
      have := h (gens j) ⟨fun j' => if j' = j then 1 else 0, fun i => by
        simp only [hfs, hmul]; simp⟩
      simpa only [dot, hfs, hmul, hzero] using this
  have hB : ∀ t, normal t = true → InOrtho R gens (coPBW R G t) := by
    intro t _
    rw [hortho]
    intro j
    simp only [coPBW]
    have := hnfsum Finset.univ (gens j) (fun u => basisVec R u) t
    rw [← hdecomp (gens j)] at this
    rw [← this]
    exact G.nf_gen_zero j t
  have hC : ∀ t s, normal t = true → normal s = true →
      coPBW R G t s = if s = t then R.one else R.zero := by
    intro t s _ hs
    simp only [coPBW]
    rw [G.nf_normal s t hs, hbv]
    by_cases h : t = s
    · subst h; simp [hone]
    · rw [if_neg h, if_neg (Ne.symm h)]; rfl
  have hexp : ∀ c u, coPBWExpand R G c u =
      ∑ t, if normal t = true then c t * G.nf (basisVec R u) t else 0 := by
    intro c u; simp only [coPBWExpand, coPBW, hfs, hmul, hzero]
  have hE : ∀ coeffs : Fin N → K, (∀ i, normal i = false → coeffs i = R.zero) →
      ∀ t, normal t = true → coPBWExpand R G coeffs t = coeffs t := by
    intro coeffs _ t ht
    have hn : ∀ i, G.nf (basisVec R t) i = basisVec R t i := fun i => G.nf_normal t i ht
    simp only [hexp, hn]
    rw [Finset.sum_eq_single t]
    · simp [ht, hbv]
    · intro b _ hb
      split_ifs <;> simp [hbv, hb]
    · simp
  refine ⟨hA, hB, hC, ?_, ?_, ?_⟩
  · intro c hc u
    obtain ⟨co, hco⟩ := G.nf_sub_inSpan (basisVec R u)
    have h1 := hspan c hc _ co (fun i => by simpa only [hfs, hmul] using hco i)
    simp only [hsub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h1
    rw [hexp]
    have h2 : ∑ i, basisVec R u i * c i = c u := by simp [hbv]
    rw [h2] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with hn
    · ring
    · rw [G.nf_supp _ t (by simpa using hn)]; exact zero_mul _
  · intro coeffs h0 h t ht
    rw [← hE coeffs h0 t ht]; exact h t
  · intro a h0
    refine ⟨?_, fun i => ?_⟩
    · rw [hortho]
      intro j
      have : ∀ i, coPBWExpand R G a i = ∑ t, (if normal t = true then a t else 0) * coPBW R G t i := by
        intro i; rw [hexp]; refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp [coPBW]
      simp only [this, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with hn
      · have := (hortho _).mp (hB t hn) j
        simp only [mul_left_comm (gens j _), ← Finset.mul_sum, this, mul_zero]
      · simp
    · split_ifs with hn
      · exact hE a h0 i hn
      · exact (h0 i (by simpa using hn)).symm


theorem iadd (a b : ℤ) : intRing.add a b = a + b := rfl
theorem imul (a b : ℤ) : intRing.mul a b = a * b := rfl
theorem ineg (a : ℤ) : intRing.neg a = -a := rfl
theorem izero : intRing.zero = 0 := rfl
theorem ione : intRing.one = 1 := rfl
theorem fs5 (f : Fin 5 → ℤ) : finSum intRing f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) := rfl
theorem fs4 (f : Fin 4 → ℤ) : finSum intRing f = f 0 + (f 1 + (f 2 + (f 3 + 0))) := rfl
theorem ptab (j i : Fin 5) : pentagonGens j i = if i = j then 1 else if i = j + 1 then -1 else 0 := by
  revert j i; decide
theorem mtab (j : Fin 4) (i : Fin 5) : monGens j i = if i.val = j.val then 1 else 0 := by
  revert j i; decide
theorem atab (i : Fin 5) : assNormal i = decide (i = 0) := by revert i; decide
theorem mntab (i : Fin 5) : monNormal i = decide (i = 4) := by revert i; decide
theorem bv (t i : Fin 5) : basisVec intRing t i = if i = t then 1 else 0 := rfl
theorem vs (u v : Fin 5 → ℤ) (i : Fin 5) : vecSub intRing u v i = u i - v i := rfl

/-- Normal form for the associative case: total sum placed on T0. -/
def nfAss (v : Fin 5 → ℤ) : Fin 5 → ℤ := fun i => if i = 0 then v 0 + v 1 + v 2 + v 3 + v 4 else 0

def GAss : GroebnerNF intRing pentagonGens assNormal where
  nf := nfAss
  nf_add := by intro u v i; simp only [nfAss, iadd]; split_ifs <;> ring
  nf_smul := by intro a u i; simp only [nfAss, imul]; split_ifs <;> ring
  nf_supp := by intro v i h; simp only [atab, decide_eq_false_iff_not] at h; simp [nfAss, h, izero]
  nf_normal := by
    intro t i h; simp only [atab, decide_eq_true_eq] at h; subst h
    fin_cases i <;> simp [nfAss, bv]
  nf_sub_inSpan := by
    intro v
    refine ⟨![v 0 - (v 0 + v 1 + v 2 + v 3 + v 4), v 0 + v 1 - (v 0 + v 1 + v 2 + v 3 + v 4),
      v 0 + v 1 + v 2 - (v 0 + v 1 + v 2 + v 3 + v 4), -v 4, 0], fun i => ?_⟩
    fin_cases i <;> simp [vs, fs5, imul, ptab, nfAss] <;> ring
  nf_gen_zero := by
    intro j i; fin_cases j <;> fin_cases i <;> simp [nfAss, ptab, izero]

/-- Normal form for the monomial case: projection onto T4. -/
def nfMon (v : Fin 5 → ℤ) : Fin 5 → ℤ := fun i => if i = 4 then v 4 else 0

def GMon : GroebnerNF intRing monGens monNormal where
  nf := nfMon
  nf_add := by intro u v i; simp only [nfMon, iadd]; split_ifs <;> ring
  nf_smul := by intro a u i; simp only [nfMon, imul]; split_ifs <;> ring
  nf_supp := by intro v i h; simp only [mntab, decide_eq_false_iff_not] at h; simp [nfMon, h, izero]
  nf_normal := by
    intro t i h; simp only [mntab, decide_eq_true_eq] at h; subst h
    fin_cases i <;> simp [nfMon, bv]
  nf_sub_inSpan := by
    intro v
    refine ⟨![v 0, v 1, v 2, v 3], fun i => ?_⟩
    fin_cases i <;> simp [vs, fs4, imul, mtab, nfMon]
  nf_gen_zero := by
    intro j i; fin_cases j <;> fin_cases i <;> simp [nfMon, mtab, izero]

end OMA.P_mo_251180

open OMA.S_mo_251180 OMA.P_mo_251180 in
/-- General part: transfer to a commutative ring and use linearity of the normal form;
concrete parts: explicit normal forms (total sum at T0, resp. projection to T4). -/
theorem OMA.solution : type_of% @OMA.S_mo_251180.main := by
  refine ⟨fun {K} R {N m} gens normal G => part1 R gens normal G, ⟨GAss, ?_, ?_⟩, ⟨GMon, ?_, ?_⟩⟩
  · intro u; fin_cases u <;> rfl
  · intro c
    simp only [InOrtho, dot, fs5, imul, izero, ptab]
    constructor
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp at h0 h1 h2 h3
      fin_cases i <;> simp <;> omega
    · intro h j
      have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
      simp at h1 h2 h3 h4
      fin_cases j <;> simp <;> omega
  · intro u; fin_cases u <;> rfl
  · intro c
    simp only [InOrtho, dot, fs5, imul, izero, mtab]
    constructor
    · intro h i hi
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp at h0 h1 h2 h3
      fin_cases i <;> simp_all
    · intro h j
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp at h0 h1 h2 h3
      fin_cases j <;> simp_all
