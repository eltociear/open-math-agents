import OMAStatements.S_mo_360017
import Mathlib

namespace OMA.Sol360017
open OMA.S_mo_360017

section
variable {R : Type} [CommRing R] {g : Nat}

theorem add_eq (u v : SurfaceH1 R g) : h1Add u v = u + v := by
  funext i; rfl

theorem lc_eq {k : Nat} (c : Fin k → R) (v : Fin k → SurfaceH1 R g) :
    h1LinComb c v = ∑ i, c i • v i := by
  funext j
  ext <;> simp [h1LinComb, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]

/-- omega as a bilinear map. -/
noncomputable def B : SurfaceH1 R g →ₗ[R] SurfaceH1 R g →ₗ[R] R :=
  LinearMap.mk₂ R omega
    (fun a b c => by simp only [omega, ← Finset.sum_add_distrib]; congr 1; funext i; simp; ring)
    (fun r a b => by simp only [omega, smul_eq_mul, Finset.mul_sum]; congr 1; funext i; simp; ring)
    (fun a b c => by simp only [omega, ← Finset.sum_add_distrib]; congr 1; funext i; simp; ring)
    (fun r a b => by simp only [omega, smul_eq_mul, Finset.mul_sum]; congr 1; funext i; simp; ring)

theorem B_apply (u v : SurfaceH1 R g) : B u v = omega u v := rfl

theorem omega_self (u : SurfaceH1 R g) : omega u u = 0 := by
  simp [omega, mul_comm]

theorem omega_anti (u v : SurfaceH1 R g) : omega u v = -omega v u := by
  simp only [omega, ← Finset.sum_neg_distrib]; congr 1; funext i; ring

theorem omega_basisA (x : SurfaceH1 R g) (i : Fin g) : omega x (basisA i) = -(x i).2 := by
  simp [omega, basisA, apply_ite, mul_ite]

theorem omega_basisB (x : SurfaceH1 R g) (i : Fin g) : omega x (basisB i) = (x i).1 := by
  simp [omega, basisB, apply_ite, mul_ite]

theorem omega_AB (i : Fin g) : omega (basisA (R := R) i) (basisB i) = 1 := by
  rw [omega_basisB]; simp [basisA]

end

theorem bad_fst {R : Type} [CommRing R] {g : Nat} (hg : 2 ≤ g) (i j : Fin g) :
    (badHalfBasis (R := R) hg i j).1 =
      if (i.val = 0 ∧ j.val = 0) ∨ (2 ≤ i.val ∧ j.val + 1 = i.val) then 1 else 0 := by
  obtain ⟨n, hn⟩ := i
  rcases n with _ | _ | m
  · change (basisA (R := R) (g := g) ⟨0, by omega⟩ j).1 = _
    simp only [basisA, Fin.ext_iff]; split_ifs <;> simp_all
  · change (basisB (R := R) (g := g) ⟨0, by omega⟩ j).1 = _
    simp only [basisB, Fin.ext_iff]; split_ifs <;> simp_all
  · change (basisA (R := R) (g := g) ⟨m + 1, by omega⟩ j).1 = _
    simp only [basisA, Fin.ext_iff]; split_ifs <;> simp_all

theorem bad_snd {R : Type} [CommRing R] {g : Nat} (hg : 2 ≤ g) (i j : Fin g) :
    (badHalfBasis (R := R) hg i j).2 = if i.val = 1 ∧ j.val = 0 then 1 else 0 := by
  obtain ⟨n, hn⟩ := i
  rcases n with _ | _ | m
  · change (basisA (R := R) (g := g) ⟨0, by omega⟩ j).2 = _
    simp only [basisA, Fin.ext_iff]; split_ifs <;> simp_all
  · change (basisB (R := R) (g := g) ⟨0, by omega⟩ j).2 = _
    simp only [basisB, Fin.ext_iff]; split_ifs <;> simp_all
  · change (basisA (R := R) (g := g) ⟨m + 1, by omega⟩ j).2 = _
    simp only [basisA, Fin.ext_iff]; split_ifs <;> simp_all

theorem bad_indep {R : Type} [CommRing R] {g : Nat} (hg : 2 ≤ g) (c : Fin g → R)
    (hc : h1LinComb c (badHalfBasis hg) = (fun _ => (0, 0))) (i : Fin g) : c i = 0 := by
  have hcj : ∀ j : Fin g, (∑ k : Fin g, c k * (badHalfBasis (R := R) hg k j).1 = 0) ∧
      (∑ k : Fin g, c k * (badHalfBasis (R := R) hg k j).2 = 0) := by
    intro j
    have := congrFun hc j
    simp only [h1LinComb, Prod.mk.injEq] at this
    exact this
  by_cases h0 : i.val = 0
  · have := (hcj ⟨0, by omega⟩).1
    rw [Finset.sum_eq_single i] at this
    · rw [bad_fst] at this; simpa [h0] using this
    · intro k _ hk; rw [bad_fst, if_neg]; · ring
      intro h; rcases h with h | h
      · exact hk (Fin.ext (by omega))
      · first | (simp at h; done) | (simp at h; omega)
    · simp
  by_cases h1 : i.val = 1
  · have := (hcj ⟨0, by omega⟩).2
    rw [Finset.sum_eq_single i] at this
    · rw [bad_snd] at this; simpa [h1] using this
    · intro k _ hk; rw [bad_snd, if_neg]; · ring
      intro h; exact hk (Fin.ext (by simp at h; omega))
    · simp
  · have := (hcj ⟨i.val - 1, by omega⟩).1
    rw [Finset.sum_eq_single i] at this
    · rw [bad_fst] at this; simpa [show 2 ≤ i.val by omega, show i.val - 1 + 1 = i.val by omega]
        using this
    · intro k _ hk; rw [bad_fst, if_neg]; · ring
      intro h; simp at h; exact hk (Fin.ext (by omega))
    · simp

theorem gram_schmidt (F : Type) [Field F] (g : Nat) (v : Fin g → SurfaceH1 F g)
    (hv : ∀ c : Fin g → F, h1LinComb c v = (fun _ => (0, 0)) → ∀ i : Fin g, c i = 0)
    (hiso : ∀ i j : Fin g, omega (v i) (v j) = 0) :
    ∃ w : Fin g → SurfaceH1 F g,
      (∀ i j : Fin g, omega (w i) (w j) = 0) ∧
      (∀ i j : Fin g, omega (v i) (w j) = if i = j then 1 else 0) ∧
      (∀ u : SurfaceH1 F g, ∃ a b : Fin g → F,
        u = h1Add (h1LinComb a v) (h1LinComb b w)) := by
  classical
  have hv' : ∀ c : Fin g → F, ∑ i, c i • v i = 0 → ∀ i, c i = 0 := by
    intro c hc; apply hv c; rw [lc_eq, hc]; rfl
  -- nondegeneracy
  have nondeg : ∀ x : SurfaceH1 F g, (∀ u, omega x u = 0) → x = 0 := by
    intro x hx
    funext i
    have h1 := hx (basisB i); have h2 := hx (basisA i)
    rw [omega_basisB] at h1; rw [omega_basisA, neg_eq_zero] at h2
    exact Prod.ext h1 h2
  let Φ : SurfaceH1 F g →ₗ[F] (Fin g → F) := LinearMap.pi (fun i => B (v i))
  have hΦ : ∀ u i, Φ u i = omega (v i) u := fun u i => rfl
  have surj : LinearMap.range Φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let lam : Fin g → F := fun i => f (fun j => if i = j then 1 else 0)
    have hfx : ∀ x, f x = ∑ i, x i * lam i := by
      intro x; rw [LinearMap.pi_apply_eq_sum_univ]; simp [lam, smul_eq_mul]
    have key : ∀ u, omega (∑ i, lam i • v i) u = ∑ i, (Φ u) i * lam i := by
      intro u
      rw [← B_apply, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hΦ, B_apply, mul_comm]
    have hzero : ∑ i, lam i • v i = 0 := by
      apply nondeg
      intro u
      rw [key, ← hfx]
      exact LinearMap.mem_ker.1 (hf (LinearMap.mem_range_self Φ u))
    apply hf0
    apply LinearMap.ext
    intro x
    rw [hfx]
    simp [hv' lam hzero]
  have hex : ∀ j, ∃ x, Φ x = fun i => if i = j then (1 : F) else 0 := by
    intro j
    have : (fun i => if i = j then (1 : F) else 0) ∈ LinearMap.range Φ := by
      rw [surj]; trivial
    exact LinearMap.mem_range.1 this
  choose w' hw' using hex
  have hvw' : ∀ i j, omega (v i) (w' j) = if i = j then 1 else 0 := by
    intro i j; rw [← hΦ, hw']
  let c : Fin g → Fin g → F := fun i j => if i < j then -omega (w' i) (w' j) else 0
  let w : Fin g → SurfaceH1 F g := fun j => w' j + ∑ k, c j k • v k
  have e1 : ∀ x i, omega x (w i) = omega x (w' i) + ∑ k, c i k * omega x (v k) := by
    intro x i
    simp only [w, ← B_apply, map_add, map_sum, map_smul, smul_eq_mul]
  have e2 : ∀ i y, omega (w i) y = omega (w' i) y + ∑ k, c i k * omega (v k) y := by
    intro i y
    rw [omega_anti, e1, neg_add, omega_anti y (w' i), neg_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [omega_anti y (v k)]; ring
  have hvw : ∀ i j, omega (v i) (w j) = if i = j then 1 else 0 := by
    intro i j; rw [e1, hvw']; simp [hiso]
  have hw'v : ∀ i l, omega (w' i) (v l) = -(if l = i then 1 else 0) := by
    intro i l; rw [omega_anti, hvw']
  refine ⟨w, ?_, hvw, ?_⟩
  · intro i j
    rw [e2, e1]
    simp only [hw'v, hvw, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [c]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h]; ring
    · subst h; rw [omega_self]; simp
    · rw [if_pos h, if_neg (not_lt.2 h.le), omega_anti (w' j) (w' i)]; ring
  · let f : Fin g ⊕ Fin g → SurfaceH1 F g := Sum.elim v w
    have hli : LinearIndependent F f := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fintype.sum_sum_type] at ha
      simp only [f, Sum.elim_inl, Sum.elim_inr] at ha
      have hb : ∀ k, a (Sum.inr k) = 0 := by
        intro k
        have := congrArg (B (v k)) ha
        simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul, B_apply, hiso, hvw,
          mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one] at this
        simpa using this
      have ha2 : ∀ k, a (Sum.inl k) = 0 := by
        apply hv' (fun k => a (Sum.inl k))
        simpa [hb] using ha
      intro s; cases s with
      | inl k => exact ha2 k
      | inr k => exact hb k
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by
      simp [Module.finrank_pi_fintype, Module.finrank_prod]; ring)
    intro u
    have hu : u ∈ Submodule.span F (Set.range f) := by rw [hspan]; trivial
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hu
    refine ⟨fun k => cc (Sum.inl k), fun k => cc (Sum.inr k), ?_⟩
    rw [add_eq, lc_eq, lc_eq, ← hcc, Fintype.sum_sum_type]
    rfl

end OMA.Sol360017

open OMA.Sol360017 in
/-- omega is alternating/bilinear; PL duality kills omega on im(bdry); C_bad contains a_0,b_0 with
omega = 1; a handlebody-type model realizes span(a_i); symplectic Gram-Schmidt via nondegeneracy. -/
theorem OMA.solution : type_of% @OMA.S_mo_360017.main := by
  have part2 : ∀ (R : Type) [CommRing R] (g : Nat) (X : OMA.S_mo_360017.Bounding3Manifold R g)
      (b1 b2 : X.H2rel), OMA.S_mo_360017.omega (X.bdry b1) (X.bdry b2) = 0 := by
    intro R _ g X b1 b2
    rw [X.pl_duality, X.exact_im_ker, X.pl_zero_right]
  refine ⟨?_, part2, ?_, ?_, ?_, gram_schmidt⟩
  · intro R _ g u v
    refine ⟨omega_self u, omega_anti u v, ?_⟩
    funext i
    simp [OMA.S_mo_360017.sympJ, OMA.S_mo_360017.h1Smul]
  · intro F _ u v _ ⟨c, hc⟩
    subst hc
    simp only [OMA.S_mo_360017.omega, OMA.S_mo_360017.h1Smul]
    apply Finset.sum_eq_zero
    intro i _; ring
  · intro R _ g hg
    refine ⟨fun _ c hc i => bad_indep hg c hc i, fun h1 X hX => ?_⟩
    obtain ⟨b0, hb0⟩ := hX ⟨0, by omega⟩
    obtain ⟨b1, hb1⟩ := hX ⟨1, by omega⟩
    have h := part2 R g X b0 b1
    rw [hb0, hb1] at h
    change OMA.S_mo_360017.omega (OMA.S_mo_360017.basisA (R := R) (g := g) ⟨0, by omega⟩)
      (OMA.S_mo_360017.basisB ⟨0, by omega⟩) = 0 at h
    rw [omega_AB] at h
    exact h1 h
  · intro R _ g
    refine ⟨{ H1X := Fin g → R
              H2rel := Fin g
              bdry := OMA.S_mo_360017.basisA
              incl := fun v i => (v i).2
              zeroX := 0
              addX := (· + ·)
              smulX := fun c x => c • x
              incl_add := by intros; rfl
              incl_smul := by intros; rfl
              exact_im_ker := fun b => by
                funext i; simp [OMA.S_mo_360017.basisA, apply_ite]
              plPairing := fun b x => x b
              pl_zero_right := fun _ => rfl
              pl_duality := fun b v => by rw [omega_anti, omega_basisA]; simp }, ?_⟩
    intro i
    exact ⟨i, rfl⟩
