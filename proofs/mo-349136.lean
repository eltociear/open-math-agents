import OMAStatements.S_mo_349136

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_349136

lemma abs_le_one_of_prob {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set X) :
    |(P A).toReal - (Q A).toReal| ≤ 1 := by
  have h1 : (P A).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h2 : (Q A).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h3 : 0 ≤ (P A).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (Q A).toReal := ENNReal.toReal_nonneg
  rw [abs_le]; constructor <;> linarith

lemma tv_bdd {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove (Set.range fun A : {A : Set X // MeasurableSet A} =>
      |(P A.1).toReal - (Q A.1).toReal|) :=
  ⟨1, by rintro _ ⟨A, rfl⟩; exact abs_le_one_of_prob P Q A.1⟩

lemma tv_le_one {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : tv P Q ≤ 1 := by
  unfold tv
  haveI : Nonempty {A : Set X // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun A => abs_le_one_of_prob P Q A.1

lemma le_tv {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set X) (hA : MeasurableSet A) :
    |(P A).toReal - (Q A).toReal| ≤ tv P Q :=
  le_ciSup (tv_bdd P Q) ⟨A, hA⟩

lemma dob_bdd {X : Type*} [MeasurableSpace X] (K : Kernel X X) [IsMarkovKernel K] :
    BddAbove (Set.range fun p : X × X => tv (K p.1) (K p.2)) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact tv_le_one _ _⟩

end OMA.S_mo_349136

open OMA.S_mo_349136 in
theorem OMA.solution : type_of% @OMA.S_mo_349136.main := by
  intro E _ _ _ _ _ ε δ hε hδ hδ1
  constructor
  · -- the kernel x ↦ (1-δ) δ_x + δ δ_0
    let μ : E → Measure E := fun x =>
      ENNReal.ofReal (1 - δ) • Measure.dirac x + ENNReal.ofReal δ • Measure.dirac 0
    have hμ : ∀ x A, MeasurableSet A → μ x A =
        ENNReal.ofReal (1 - δ) * A.indicator 1 x + ENNReal.ofReal δ * A.indicator 1 0 := by
      intro x A hA
      simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    have hmeas : Measurable μ := by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      simp only [hμ _ A hA]
      exact ((measurable_one.indicator hA).const_mul _).add measurable_const
    let K : Kernel E E := ⟨μ, hmeas⟩
    have hK : ∀ x, K x = μ x := fun _ => rfl
    have hprob : ∀ x, IsProbabilityMeasure (K x) := fun x => ⟨by
      rw [hK, hμ x _ MeasurableSet.univ]
      simp only [Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hδ]
      simp⟩
    haveI : IsMarkovKernel K := ⟨hprob⟩
    have htoReal : ∀ x A, MeasurableSet A → (K x A).toReal =
        (1 - δ) * A.indicator 1 x + δ * A.indicator 1 0 := by
      intro x A hA
      rw [hK, hμ x A hA]
      by_cases h1 : x ∈ A <;> by_cases h2 : (0:E) ∈ A <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, ENNReal.toReal_add,
          ENNReal.toReal_ofReal, hδ, (by linarith : (0:ℝ) ≤ 1 - δ)]
    refine ⟨K, inferInstance, fun x => ?_, ?_⟩
    · have hS : MeasurableSet {y : E | ε < dist y x} :=
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
      rw [hK, hμ x _ hS]
      have h1 : ({y : E | ε < dist y x}).indicator (1 : E → ENNReal) x = 0 := by
        apply Set.indicator_of_notMem
        simp [hε.le]
      rw [h1, mul_zero, zero_add]
      calc ENNReal.ofReal δ * _ ≤ ENNReal.ofReal δ * 1 := by
            gcongr
            simp only [Set.indicator_apply, Pi.one_apply]
            split_ifs <;> simp
        _ = _ := mul_one _
    · apply le_antisymm
      · obtain ⟨v, hv⟩ := exists_ne (0 : E)
        refine le_trans ?_ (le_ciSup (dob_bdd K) (v, 0))
        have hA : MeasurableSet ({v} : Set E) := measurableSet_singleton v
        refine le_trans ?_ (le_tv _ _ {v} hA)
        rw [htoReal v _ hA, htoReal 0 _ hA]
        have e1 : ({v} : Set E).indicator (1 : E → ℝ) v = 1 := by simp
        have e2 : ({v} : Set E).indicator (1 : E → ℝ) 0 = 0 := by simp [hv.symm]
        rw [e1, e2, show (1 - δ) * 1 + δ * 0 - ((1 - δ) * 0 + δ * 0) = 1 - δ by ring,
          abs_of_nonneg (by linarith)]
      · unfold dobrushin
        exact ciSup_le fun p => by
          unfold tv
          haveI : Nonempty {A : Set E // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
          refine ciSup_le fun A => ?_
          rw [htoReal _ _ A.2, htoReal _ _ A.2]
          have hI : ∀ z : E, 0 ≤ A.1.indicator (1 : E → ℝ) z ∧ A.1.indicator (1 : E → ℝ) z ≤ 1 := by
            intro z
            by_cases h : z ∈ A.1 <;> simp [h]
          obtain ⟨ha0, ha1⟩ := hI p.1
          obtain ⟨hb0, hb1⟩ := hI p.2
          rw [show (1 - δ) * A.1.indicator 1 p.1 + δ * A.1.indicator 1 0 -
              ((1 - δ) * A.1.indicator 1 p.2 + δ * A.1.indicator 1 0) =
              (1 - δ) * (A.1.indicator 1 p.1 - A.1.indicator 1 p.2) by ring,
            abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - δ)]
          have : |A.1.indicator (1 : E → ℝ) p.1 - A.1.indicator 1 p.2| ≤ 1 :=
            abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (A.1.indicator (1 : E → ℝ) p.1 - A.1.indicator 1 p.2)]
  · rintro r ⟨K, hK, hfar, rfl⟩
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := (3 * ε / ‖v‖) • v with hu
    have hun : ‖u‖ = 3 * ε := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    let pts : ℕ → E := fun i => (i : ℝ) • u
    let B : ℕ → Set E := fun i => Metric.closedBall (pts i) ε
    have hBm : ∀ i, MeasurableSet (B i) := fun i => Metric.isClosed_closedBall.measurableSet
    have hdist : ∀ i j : ℕ, i ≠ j → 3 * ε ≤ dist (pts i) (pts j) := by
      intro i j hij
      simp only [pts, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hun]
      have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
        rcases lt_or_gt_of_ne hij with h | h
        · rw [abs_sub_comm, abs_of_pos (by exact_mod_cast (sub_pos.mpr (by exact_mod_cast h) : (0:ℝ) < j - i))]
          have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
          linarith
        · rw [abs_of_pos (by exact_mod_cast (sub_pos.mpr (by exact_mod_cast h) : (0:ℝ) < i - j))]
          have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
          linarith
      nlinarith
    have hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (B i) (B j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro y hyi hyj
      have h1 : dist y (pts i) ≤ ε := hyi
      have h2 : dist y (pts j) ≤ ε := hyj
      have := hdist i j hij
      have := dist_triangle_left (pts i) (pts j) y
      linarith
    have hbig : ∀ i, 1 - δ ≤ (K (pts i) (B i)).toReal := by
      intro i
      have hcov : (Set.univ : Set E) ⊆ B i ∪ {y | ε < dist y (pts i)} := by
        intro y _
        by_cases h : dist y (pts i) ≤ ε
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge h)
      have h1 : (1 : ENNReal) ≤ K (pts i) (B i) + ENNReal.ofReal δ := by
        calc (1 : ENNReal) = K (pts i) Set.univ := measure_univ.symm
          _ ≤ K (pts i) (B i ∪ {y | ε < dist y (pts i)}) := measure_mono hcov
          _ ≤ K (pts i) (B i) + K (pts i) {y | ε < dist y (pts i)} := measure_union_le _ _
          _ ≤ _ := by gcongr; exact hfar _
      have h2 : K (pts i) (B i) ≠ ⊤ := measure_ne_top _ _
      have h3 := ENNReal.toReal_mono (by finiteness) h1
      rw [ENNReal.toReal_add h2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at h3
      simp at h3
      linarith
    set M : ℕ := ⌈1 / η⌉₊ + 1 with hM
    have hM1 : 1 ≤ M := by omega
    have hMη : 1 / (M : ℝ) < η := by
      have : 1 / η < M := by
        rw [hM]; push_cast
        exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at this
      linarith
    have hsum : ∑ i ∈ Finset.Icc 1 M, (K (pts 0) (B i)).toReal ≤ 1 := by
      rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), ← measure_biUnion_finset]
      · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      · intro i _ j _ hij; exact hdisj i j hij
      · intro i _; exact hBm i
    have hex : ∃ i ∈ Finset.Icc 1 M, (K (pts 0) (B i)).toReal ≤ 1 / M := by
      by_contra h
      push_neg at h
      have := Finset.sum_lt_sum_of_nonempty ⟨1, by simp [hM1]⟩ h
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at this
      have hM0 : (M : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel] at this
      rw [mul_one_div_cancel hM0] at this
      linarith
    obtain ⟨i, hi, hile⟩ := hex
    have hi0 : i ≠ 0 := by simp at hi; omega
    have htv := le_tv (K (pts i)) (K (pts 0)) (B i) (hBm i)
    have hd := le_ciSup (dob_bdd K) (pts i, pts 0)
    have habs : (K (pts i) (B i)).toReal - (K (pts 0) (B i)).toReal ≤
        |(K (pts i) (B i)).toReal - (K (pts 0) (B i)).toReal| := le_abs_self _
    have := hbig i
    unfold dobrushin
    simp only at hd
    linarith
