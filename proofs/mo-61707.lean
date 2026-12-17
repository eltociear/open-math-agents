import OMAStatements.S_mo_61707
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

namespace OMA.P_mo_61707
open OMA.S_mo_61707

lemma dot_sub {n : Nat} (a b v : Fin n → ℚ) : dotQ (a - b) v = dotQ a v - dotQ b v := by
  unfold dotQ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [sub_mul]

lemma wr_trans {k w : Nat} {L R : Fin w → Fin k} {a b c : Fin k}
    (h1 : WallReach L R a b) (h2 : WallReach L R b c) : WallReach L R a c := by
  induction h1 with
  | refl => exact h2
  | step τ h _ ih => exact .step τ h (ih h2)

lemma wr_symm {k w : Nat} {L R : Fin w → Fin k} {a b : Fin k}
    (h1 : WallReach L R a b) : WallReach L R b a := by
  induction h1 with
  | refl => exact .refl _
  | step τ h _ ih =>
    refine wr_trans ih (.step τ ?_ (.refl _))
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h

lemma eq_of_reach {n : Nat} (F : CompleteToricFan n) (m : CartierData F)
    (hm : ∀ C, interPair F m C = 0) : ∀ σ₁ σ₂, m.1 σ₁ = m.1 σ₂ := by
  have hwall : ∀ τ, m.1 (F.wallLeft τ) = m.1 (F.wallRight τ) := by
    intro τ
    rw [← sub_eq_zero]
    apply F.wall_span τ
    · intro ρ hρ
      obtain ⟨h1, h2⟩ := F.wall_subset τ ρ hρ
      rw [dot_sub, m.2 _ _ ρ h1 h2, sub_self]
    · have := hm (Pi.single τ 1)
      change ∑ τ' : Fin F.numWalls, (Pi.single τ (1 : ℚ) : Fin F.numWalls → ℚ) τ' *
        dotQ (m.1 (F.wallLeft τ') - m.1 (F.wallRight τ')) (F.wallStep τ') = 0 at this
      rw [Finset.sum_eq_single τ] at this
      · simpa using this
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ τ) h
  intro σ₁ σ₂
  have h := F.wall_connected σ₁ σ₂
  induction h with
  | refl => rfl
  | step τ h _ ih =>
    rw [← ih]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hwall]
    · rw [← h1, ← h2, hwall]

lemma numEquiv_bot {n : Nat} (F : CompleteToricFan n) : NumEquivDiv F = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  have hm : ∀ C, interPair F m C = 0 := by
    intro C
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 hx) C
    simpa [picCurvePair] using this
  refine ⟨m.1 ⟨0, F.maxCones_nonempty⟩, fun σ => eq_of_reach F m hm σ _⟩

lemma pair_inj {n : Nat} (F : CompleteToricFan n) : Function.Injective (picCurvePair F) := by
  rw [← LinearMap.ker_eq_bot]
  exact numEquiv_bot F

/-- The explicit fan. -/
def wl : Fin 2 → Fin 3 := fun τ => ⟨τ.val, by omega⟩
def wrr : Fin 2 → Fin 3 := fun τ => ⟨τ.val + 1, by omega⟩

lemma conn : ∀ σ₁ σ₂ : Fin 3, WallReach wl wrr σ₁ σ₂ := by
  have w01 : WallReach wl wrr 0 1 := .step 0 (Or.inl ⟨rfl, rfl⟩) (.refl _)
  have w12 : WallReach wl wrr 1 2 := .step 1 (Or.inl ⟨rfl, rfl⟩) (.refl _)
  have key : ∀ σ : Fin 3, WallReach wl wrr σ 1 := by
    intro σ
    fin_cases σ
    · exact w01
    · exact .refl _
    · exact wr_symm w12
  intro σ₁ σ₂
  exact wr_trans (key σ₁) (wr_symm (key σ₂))

def fan : CompleteToricFan 2 where
  numRays := 2
  rayGen := fun _ => ![1, 0]
  numMaxCones := 3
  maxCones_nonempty := by norm_num
  coneHasRay := fun σ ρ => (σ.val == ρ.val) || (σ.val == ρ.val + 1)
  numWalls := 2
  wallLeft := wl
  wallRight := wrr
  wallHasRay := fun τ ρ => τ.val == ρ.val
  wallStep := fun _ => ![0, 1]
  wall_subset := by decide
  wall_span := by
    intro τ m h1 h2
    have := h1 ⟨τ.val, τ.isLt⟩ (by simp)
    simp [dotQ, Fin.sum_univ_two] at this h2
    funext i
    fin_cases i
    · simpa using this
    · simpa using h2
  wall_connected := conn

instance : NeZero fan.numMaxCones := ⟨by decide⟩
instance : NeZero fan.numRays := ⟨by decide⟩

def fv (m : CartierData fan) : Fin 3 → Fin 2 → ℚ := m.1

lemma fv_add (a b : CartierData fan) : fv (a + b) = fv a + fv b := rfl
lemma fv_smul (c : ℚ) (a : CartierData fan) : fv (c • a) = c • fv a := rfl

def phi : CartierData fan →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun m := ![fv m 0 1 - fv m 1 1, fv m 1 1 - fv m 2 1]
  map_add' a b := by
    ext i; fin_cases i <;> simp [fv_add] <;> ring
  map_smul' c a := by
    ext i; fin_cases i <;> simp [fv_smul] <;> ring

lemma phi_apply (m : CartierData fan) :
    phi m = ![fv m 0 1 - fv m 1 1, fv m 1 1 - fv m 2 1] := rfl

def W (v : Fin 2 → ℚ) : Fin 3 → Fin 2 → ℚ := ![![0, v 0 + v 1], ![0, v 1], ![0, 0]]

lemma W0 (v : Fin 2 → ℚ) (σ : Fin 3) : W v σ 0 = 0 := by
  fin_cases σ <;> rfl

lemma phi_surj : Function.Surjective phi := by
  intro v
  refine ⟨⟨W v, ?_⟩, ?_⟩
  · show ∀ σ₁ σ₂ ρ, _
    intro σ₁ σ₂ ρ _ _
    have e : ∀ σ : Fin 3, dotQ (W v σ) ![1, 0] = 0 := by
      intro σ
      rw [dotQ, Fin.sum_univ_two, W0]
      simp
    exact (e σ₁).trans (e σ₂).symm
  · rw [phi_apply]
    change ![W v 0 1 - W v 1 1, W v 1 1 - W v 2 1] = v
    have a : W v 0 1 = v 0 + v 1 := rfl
    have b : W v 1 1 = v 1 := rfl
    have c : W v 2 1 = 0 := rfl
    rw [a, b, c]
    ext i; fin_cases i <;> simp

lemma phi_ker : PrincipalData fan = LinearMap.ker phi := by
  ext m
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨m₀, hm⟩
    have hm' : ∀ σ : Fin 3, fv m σ = m₀ := fun σ => hm σ
    ext i; fin_cases i <;> simp [phi, hm']
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [phi] at h0 h1
    have c0 : fv m 0 0 = fv m 1 0 := by
      have := m.2 (0 : Fin 3) (1 : Fin 3) (0 : Fin 2) (by decide) (by decide)
      change dotQ (fv m 0) ![1, 0] = dotQ (fv m 1) ![1, 0] at this
      simpa [dotQ, Fin.sum_univ_two] using this
    have c1 : fv m 1 0 = fv m 2 0 := by
      have := m.2 (1 : Fin 3) (2 : Fin 3) (1 : Fin 2) (by decide) (by decide)
      change dotQ (fv m 1) ![1, 0] = dotQ (fv m 2) ![1, 0] at this
      simpa [dotQ, Fin.sum_univ_two] using this
    have key : ∀ σ : Fin 3, fv m σ = fv m 1 := by
      intro σ
      funext i
      fin_cases σ <;> fin_cases i <;> simp <;> linarith
    exact ⟨fv m 1, fun σ => key σ⟩

noncomputable def picEquiv : PicQ fan ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  (Submodule.quotEquivOfEq _ _ phi_ker).trans (phi.quotKerEquivOfSurjective phi_surj)

end OMA.P_mo_61707

/-- NumEquivDiv is trivial by wall-spanning plus connectivity; N_1 surjects onto the dual by finite-dimensional duality; explicit 3-cone fan with Pic of rank 2. -/
theorem OMA.solution : type_of% @OMA.S_mo_61707.main := by
  open OMA.S_mo_61707 OMA.P_mo_61707 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n F
    refine ⟨numEquiv_bot F, ?_, Submodule.mkQ_surjective _⟩
    rw [← LinearMap.ker_eq_bot, picToN1Upper, Submodule.ker_mkQ]
    exact numEquiv_bot F
  · intro n F
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ (le_refl _)
    · intro φ
      obtain ⟨c, hc⟩ := LinearMap.flip_surjective_iff₂.2 (pair_inj F) φ
      exact ⟨Submodule.Quotient.mk c, by unfold n1LowerToPicDual; exact (Submodule.liftQ_apply _ _ _).trans hc⟩
  · intro n F R hR
    constructor
    · intro hb
      apply le_antisymm hR
      intro c hc
      have := hb.1 (a₁ := Submodule.Quotient.mk c) (a₂ := 0)
        (by simp [curveQuotToN1Lower, Submodule.Quotient.mk_eq_zero, hc])
      exact (Submodule.Quotient.mk_eq_zero R).1 this
    · rintro rfl
      refine ⟨?_, ?_⟩
      · intro x y h
        induction x using Submodule.Quotient.induction_on
        induction y using Submodule.Quotient.induction_on
        simpa [curveQuotToN1Lower] using h
      · intro y
        induction y using Submodule.Quotient.induction_on with
        | H c => exact ⟨Submodule.Quotient.mk c, by simp [curveQuotToN1Lower]⟩
  · refine ⟨fan, ⟨picEquiv⟩, ⟨?_⟩, ⟨?_⟩⟩
    · exact (Submodule.quotEquivOfEqBot _ (numEquiv_bot fan)).trans picEquiv
    · have hb : Function.Bijective (n1LowerToPicDual fan) := by
        refine ⟨?_, ?_⟩
        · rw [← LinearMap.ker_eq_bot]
          exact Submodule.ker_liftQ_eq_bot _ _ _ (le_refl _)
        · intro φ
          obtain ⟨c, hc⟩ := LinearMap.flip_surjective_iff₂.2 (pair_inj fan) φ
          exact ⟨Submodule.Quotient.mk c, by unfold n1LowerToPicDual; exact (Submodule.liftQ_apply _ _ _).trans hc⟩
      exact ((LinearEquiv.ofBijective _ hb).trans picEquiv.symm.dualMap).trans
        (Pi.basisFun ℚ (Fin 2)).toDualEquiv.symm
