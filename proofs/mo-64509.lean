import OMAStatements.S_mo_64509

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_64509
open OMA.S_mo_64509

theorem arg_Z (x : ClassPair) (h : 0 < x.1) :
    (Z x).arg = Real.pi / 2 + Real.arctan (slope x) := by
  have ha : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast h
  have him : (Z x).im = (x.1 : ℝ) := rfl
  have hre : (Z x).re = -(x.2 : ℝ) := rfl
  have hsl : slope x = (x.2 : ℝ) / (x.1 : ℝ) := rfl
  rw [Complex.arg_of_im_pos (by rw [him]; exact ha), Real.arccos_eq_pi_div_two_sub_arcsin,
    Real.arctan_eq_arcsin, Complex.norm_eq_sqrt_sq_add_sq, hre, him, hsl]
  have hs : √(1 + ((x.2 : ℝ) / (x.1 : ℝ)) ^ 2) = √((x.2 : ℝ) ^ 2 + (x.1 : ℝ) ^ 2) / (x.1 : ℝ) := by
    rw [show 1 + ((x.2 : ℝ) / (x.1 : ℝ)) ^ 2 = ((x.2 : ℝ) ^ 2 + (x.1 : ℝ) ^ 2) / (x.1 : ℝ) ^ 2 by
      field_simp; ring, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  rw [hs, neg_sq, neg_div, div_div_div_cancel_right₀ ha.ne', Real.arcsin_neg]
  ring

theorem lt_iff (x y : ClassPair) (hx : 0 < x.1) (hy : 0 < y.1) :
    slope x < slope y ↔ (Z x).arg < (Z y).arg := by
  rw [arg_Z x hx, arg_Z y hy, add_lt_add_iff_left, Real.arctan_lt_arctan_iff]

theorem le_iff (x y : ClassPair) (hx : 0 < x.1) (hy : 0 < y.1) :
    slope x ≤ slope y ↔ (Z x).arg ≤ (Z y).arg := by
  rw [← not_lt, ← not_lt, lt_iff y x hy hx]

theorem num1 (f q : ClassPair) (hf : 0 < f.1) (hq1 : q.1 = 0) (hq2 : 0 < q.2) :
    slope f < slope (f + q) := by
  have ha : (0 : ℝ) < (f.1 : ℝ) := by exact_mod_cast hf
  have hb : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hq2
  change (f.2 : ℝ) / (f.1 : ℝ) < ((f + q).2 : ℝ) / ((f + q).1 : ℝ)
  rw [Prod.fst_add, Prod.snd_add, hq1, add_zero, Int.cast_add]
  exact div_lt_div_of_pos_right (by linarith) ha

theorem num2 (f q : ClassPair) (hf : 0 < f.1) (hq1 : q.1 = 0) (hq2 : 0 ≤ q.2) :
    slope f ≤ slope (f + q) := by
  have ha : (0 : ℝ) < (f.1 : ℝ) := by exact_mod_cast hf
  have hb : (0 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hq2
  change (f.2 : ℝ) / (f.1 : ℝ) ≤ ((f + q).2 : ℝ) / ((f + q).1 : ℝ)
  rw [Prod.fst_add, Prod.snd_add, hq1, add_zero, Int.cast_add]
  exact div_le_div_of_nonneg_right (by linarith) ha.le

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem coker_ne {F E : C} (i : F ⟶ E) (hm : Mono i) (hni : ¬ IsIso i) :
    ¬ IsZero (cokernel i) := by
  intro hz
  have : Epi i := Preadditive.epi_of_isZero_cokernel i hz
  exact hni (isIso_of_mono_of_epi i)

/-- For an epimorphism the cokernel of its kernel is the target. -/
noncomputable def cokerKerIso {Q B : C} (q : Q ⟶ B) [Epi q] : cokernel (kernel.ι q) ≅ B :=
  (colimit.isColimit (parallelPair (kernel.ι q) 0)).coconePointUniqueUpToIso
    (Abelian.epiIsCokernelOfKernel (limit.cone (parallelPair q 0)) (limit.isLimit _))

theorem cl_epi (cl : C → ClassPair)
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    (hiso : ∀ {A B : C}, (A ≅ B) → cl A = cl B) {Q B : C} (q : Q ⟶ B) [Epi q] :
    cl Q = cl (kernel q) + cl B := by
  rw [hadd (kernel.ι q) inferInstance, hiso (cokerKerIso q)]

theorem core (cl : C → ClassPair)
    (hz : ∀ X, IsZero X → cl X = 0)
    (hpos : ∀ X, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2))
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    (E : C) (hE : 0 < (cl E).1) (htf : torsionFree cl E) (R : ℝ → ℝ → Prop)
    (P1 : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      (R (slope x) (slope y) ↔ R (Z x).arg (Z y).arg))
    (P2 : ∀ a b : ℝ, a < b → R a b)
    (P3 : ∀ a b c : ℝ, a ≤ b → R b c → R a c) :
    (slopeTest cl E R ↔ phaseTest cl E R) ∧
    ((∀ {A B : C}, (A ≅ B) → cl A = cl B) →
      (∀ Q : C, ∃ (B : C) (q : Q ⟶ B), Epi q ∧ (cl (kernel q)).1 = 0 ∧ torsionFree cl B) →
      (bundleTest cl E R ↔ phaseTest cl E R)) := by
  have hnz : ∀ X : C, 0 < (cl X).1 → ¬ IsZero X := by
    intro X h0 hzero
    rw [hz X hzero] at h0
    exact lt_irrefl _ h0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hs F i hm hni hF
    have hrF : 0 < (cl F).1 := htf F i hm hF
    have hE' := hadd i hm
    rcases hpos (cokernel i) (coker_ne i hm hni) with h | ⟨h1, h2⟩
    · refine (P1 _ _ hrF hE).1 (hs F i hm hni hrF ?_)
      rw [hE', Prod.fst_add]
      omega
    · refine (P1 _ _ hrF hE).1 (P2 _ _ ?_)
      rw [hE']
      exact num1 _ _ hrF h1 h2
  · intro hp F i hm hni h0 hlt
    exact (P1 _ _ h0 hE).2 (hp F i hm hni (hnz F h0))
  · intro hiso hsat
    constructor
    · intro hb F i hm hni hF
      have hrF : 0 < (cl F).1 := htf F i hm hF
      have hQne := coker_ne i hm hni
      obtain ⟨B, q, hq, hk0, hBtf⟩ := hsat (cokernel i)
      have hpe : Epi (cokernel.π i ≫ q) := epi_comp _ _
      have eqE1 := hadd i hm
      have eqQ := cl_epi cl hadd hiso q
      have eqE2 := cl_epi cl hadd hiso (cokernel.π i ≫ q)
      have hk2 : 0 ≤ (cl (kernel q)).2 := by
        by_cases hkz : IsZero (kernel q)
        · rw [hz _ hkz]
          exact le_rfl
        · rcases hpos _ hkz with h | ⟨-, h⟩
          · omega
          · exact h.le
      have eqK : cl (kernel (cokernel.π i ≫ q)) = cl F + cl (kernel q) := by
        have : cl (kernel (cokernel.π i ≫ q)) + cl B = (cl F + cl (kernel q)) + cl B := by
          rw [← eqE2, eqE1, eqQ, add_assoc]
        exact add_right_cancel this
      have hrK : 0 < (cl (kernel (cokernel.π i ≫ q))).1 := by
        rw [eqK, Prod.fst_add, hk0]
        omega
      by_cases hBz : IsZero B
      · have hQ : cl (cokernel i) = cl (kernel q) := by
          rw [eqQ, hz B hBz, add_zero]
        rcases hpos _ hQne with h | ⟨h1, h2⟩
        · rw [hQ] at h
          omega
        · refine (P1 _ _ hrF hE).1 (P2 _ _ ?_)
          rw [eqE1]
          exact num1 _ _ hrF h1 h2
      · have hrB : 0 < (cl B).1 := hBtf B (𝟙 B) inferInstance hBz
        have hlt : (cl (kernel (cokernel.π i ≫ q))).1 < (cl E).1 := by
          rw [eqE2, Prod.fst_add]
          omega
        have h1 := hb B (cokernel.π i ≫ q) hpe hBtf hrK hlt
        have h2 : slope (cl F) ≤ slope (cl (kernel (cokernel.π i ≫ q))) := by
          rw [eqK]
          exact num2 _ _ hrF hk0 hk2
        exact (P1 _ _ hrF hE).1 (P3 _ _ _ h2 h1)
    · intro hp B p hpe hBtf h0 hlt
      refine (P1 _ _ h0 hE).2 (hp (kernel p) (kernel.ι p) inferInstance ?_ (hnz _ h0))
      intro hiso'
      have := hiso (asIso (kernel.ι p))
      rw [this] at hlt
      exact lt_irrefl _ hlt

end OMA.P_mo_64509

open OMA.S_mo_64509 OMA.P_mo_64509

/-- The argument of Z x is pi/2 + arctan(slope x) for positive rank, so slope and phase orderings agree; additivity of the class on monomorphisms and the cokernel-of-kernel isomorphism reduce the three stability tests to these numerical comparisons. -/
theorem OMA.solution : type_of% @OMA.S_mo_64509.main := by
  intro C _ _
  refine ⟨?_, ?_, fun x hx => arg_Z x hx, fun x y hx hy => ⟨lt_iff x y hx hy, le_iff x y hx hy⟩, ?_⟩
  · rintro ⟨L, hL⟩
    have h1 := hL (1, 0) (by norm_num)
    have h2 := hL (1, 1) (by norm_num)
    have h3 := hL (2, 1) (by norm_num)
    have h4 : L (2, 1) = L (1, 0) + L (1, 1) := by
      rw [← map_add]
      rfl
    have e1 : slope (1, 0) = 0 := by
      change (((0 : ℤ) : ℝ)) / (((1 : ℤ) : ℝ)) = 0
      norm_num
    have e2 : slope (1, 1) = 1 := by
      change (((1 : ℤ) : ℝ)) / (((1 : ℤ) : ℝ)) = 1
      norm_num
    have e3 : slope (2, 1) = 1 / 2 := by
      change (((1 : ℤ) : ℝ)) / (((2 : ℤ) : ℝ)) = 1 / 2
      norm_num
    rw [h1, h2, h3, e1, e2, e3] at h4
    norm_num at h4
  · intro x
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have := Complex.abs_im_le_norm (Z x)
      exact this
    · have := Complex.abs_re_le_norm (Z x)
      have hre : (Z x).re = -(x.2 : ℝ) := rfl
      rw [hre, abs_neg] at this
      exact this
  · intro cl
    refine ⟨?_, ?_⟩
    · rintro ⟨X, hX, hcl⟩ ⟨L, hL⟩
      have := hL X hX
      rw [hcl, map_zero] at this
      rcases this with h | ⟨-, h⟩
      · simp at h
      · simp at h
    · intro hz hpos hadd
      refine ⟨?_, ?_, ?_⟩
      · intro X hX
        rcases hpos X hX with h | ⟨h1, h2⟩
        · left
          change (0 : ℝ) < ((cl X).1 : ℝ)
          exact_mod_cast h
        · right
          refine ⟨?_, ?_⟩
          · change ((cl X).1 : ℝ) = 0
            exact_mod_cast h1
          · change -((cl X).2 : ℝ) < 0
            have : (0 : ℝ) < ((cl X).2 : ℝ) := by exact_mod_cast h2
            linarith
      · intro F E i hm
        rw [hadd i hm, map_add]
      · intro E hE htf
        have c1 := core cl hz hpos hadd E hE htf (· < ·) (fun x y hx hy => lt_iff x y hx hy)
          (fun a b h => h) (fun a b c h1 h2 => lt_of_le_of_lt h1 h2)
        have c2 := core cl hz hpos hadd E hE htf (· ≤ ·) (fun x y hx hy => le_iff x y hx hy)
          (fun a b h => le_of_lt h) (fun a b c h1 h2 => le_trans h1 h2)
        exact ⟨c1.1, c2.1, fun hiso hsat => ⟨c1.2 hiso hsat, c2.2 hiso hsat⟩⟩
