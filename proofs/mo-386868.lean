import OMAStatements.S_mo_386868

universe u v w
namespace OMA.Disp386868
open TopologicalSpace OMA.S_mo_386868

lemma z2_wd : ∀ Ba Bd X Y Z : ZMod 2, X = Bd - Ba → Y + X = Z → Ba + Y = Bd + Z := by decide

lemma z2_diff : ∀ B P Q R S T : ZMod 2, P + Q = R → S + Q = T → T + T = T →
    R = (B + P) + (B + S) := by decide

section abstract
variable {M : Type*} [TopologicalSpace M] {ι : Type*} {U : ι → Opens M}
  (c : CechOneCocycle U ℤ) {κ : Type*} (V : κ → Opens M) (hV : IsOpenCover V)
  (r : κ → ι) (hr : ∀ a, V a ≤ U (r a)) (b : ∀ a, LocallyConstant ↥(V a) (ZMod 2))
  (hb : ∀ (a d : κ) (x : M) (ha : x ∈ V a) (hd : x ∈ V d),
    (c.value (r a) (r d) ⟨x, ⟨hr a ha, hr d hd⟩⟩ : ZMod 2) = b d ⟨x, hd⟩ - b a ⟨x, ha⟩)
include hb

lemma wd (i : ι) (x : M) (hx : x ∈ U i) (a d : κ) (ha : x ∈ V a) (hd : x ∈ V d) :
    b a ⟨x, ha⟩ + (c.value i (r a) ⟨x, ⟨hx, hr a ha⟩⟩ : ZMod 2) =
      b d ⟨x, hd⟩ + (c.value i (r d) ⟨x, ⟨hx, hr d hd⟩⟩ : ZMod 2) := by
  have h2 := congrArg (fun z : ℤ => (z : ZMod 2)) (c.cocycle i (r a) (r d) x hx (hr a ha) (hr d hd))
  simp only [Int.cast_add] at h2
  exact z2_wd _ _ _ _ _ (hb a d x ha hd) h2

include hV in
lemma key (i : ι) (hi : IsPreconnected (U i : Set M)) : ∃ t : ZMod 2,
    ∀ x (hx : x ∈ U i) a (ha : x ∈ V a),
      b a ⟨x, ha⟩ + (c.value i (r a) ⟨x, ⟨hx, hr a ha⟩⟩ : ZMod 2) = t := by
  classical
  letI : TopologicalSpace (ZMod 2) := ⊥
  haveI : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  choose pick hpick using hV.exists_mem
  let f : M → ZMod 2 := fun x => if hx : x ∈ U i then
    b (pick x) ⟨x, hpick x⟩ + (c.value i (r (pick x)) ⟨x, ⟨hx, hr _ (hpick x)⟩⟩ : ZMod 2) else 0
  have hf : ∀ x (hx : x ∈ U i) a (ha : x ∈ V a),
      f x = b a ⟨x, ha⟩ + (c.value i (r a) ⟨x, ⟨hx, hr a ha⟩⟩ : ZMod 2) := by
    intro x hx a ha
    simp only [f, dif_pos hx]
    exact wd c V r hr b hb i x hx _ _ _ _
  have hcont : ContinuousOn f (U i : Set M) := by
    intro x hx
    let a := pick x
    let W : Set M := (V a : Set M) ∩ (U i : Set M)
    have hWo : IsOpen W := (V a).isOpen.inter (U i).isOpen
    have hxW : x ∈ W := ⟨hpick x, hx⟩
    have hWc : ContinuousOn f W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : W.domRestrict f = fun y : W =>
          b a ⟨y.1, y.2.1⟩ + (c.value i (r a) ⟨y.1, ⟨y.2.2, hr a y.2.1⟩⟩ : ZMod 2) := by
        funext y; exact hf y.1 y.2.2 a y.2.1
      rw [e]
      have c1 : Continuous fun y : W => b a ⟨y.1, y.2.1⟩ :=
        (b a).continuous.comp (by fun_prop)
      have c2 : Continuous fun y : W => (c.value i (r a) ⟨y.1, ⟨y.2.2, hr a y.2.1⟩⟩ : ZMod 2) := by
        letI : TopologicalSpace ℤ := ⊥
        exact (continuous_of_discreteTopology (f := fun z : ℤ => (z : ZMod 2))).comp
          ((c.value i (r a)).continuous.comp (by fun_prop))
      exact c1.add c2
    exact (hWc.continuousAt (hWo.mem_nhds hxW)).continuousWithinAt
  rcases (U i : Set M).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · refine ⟨0, fun x hx => ?_⟩
    have h0 : x ∈ (U i : Set M) := hx
    rw [he] at h0
    exact h0.elim
  · refine ⟨f x0, fun x hx a ha => ?_⟩
    rw [← hf x hx a ha]
    exact hi.constant hcont hx hx0

include hV in
lemma no_refine (i0 i1 : ι) (h0 : IsPreconnected (U i0 : Set M))
    (h1 : IsPreconnected (U i1 : Set M))
    (p q : M) (hp0 : p ∈ U i0) (hp1 : p ∈ U i1) (hq0 : q ∈ U i0) (hq1 : q ∈ U i1)
    (hne : (c.value i0 i1 ⟨p, ⟨hp0, hp1⟩⟩ : ZMod 2) ≠ c.value i0 i1 ⟨q, ⟨hq0, hq1⟩⟩) : False := by
  obtain ⟨t0, ht0⟩ := key c V hV r hr b hb i0 h0
  obtain ⟨t1, ht1⟩ := key c V hV r hr b hb i1 h1
  have hd : ∀ x (hx0 : x ∈ U i0) (hx1 : x ∈ U i1),
      (c.value i0 i1 ⟨x, ⟨hx0, hx1⟩⟩ : ZMod 2) = t0 + t1 := by
    intro x hx0 hx1
    obtain ⟨a, ha⟩ := hV.exists_mem x
    rw [← ht0 x hx0 a ha, ← ht1 x hx1 a ha]
    have e1 := congrArg (fun z : ℤ => (z : ZMod 2)) (c.cocycle i0 (r a) i1 x hx0 (hr a ha) hx1)
    have e2 := congrArg (fun z : ℤ => (z : ZMod 2)) (c.cocycle i1 (r a) i1 x hx1 (hr a ha) hx1)
    have e3 := congrArg (fun z : ℤ => (z : ZMod 2)) (c.cocycle i1 i1 i1 x hx1 hx1 hx1)
    simp only [Int.cast_add] at e1 e2 e3
    exact z2_diff _ _ _ _ _ _ e1 e2 e3
  exact hne ((hd p hp0 hp1).trans (hd q hq0 hq1).symm)

end abstract

instance instFinrankRealComplexFact' : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'

abbrev S := Metric.sphere (0 : ℂ) 1

noncomputable instance instCS : ChartedSpace (EuclideanSpace ℝ (Fin 1)) S :=
  EuclideanSpace.instChartedSpaceSphere

noncomputable instance ulCS {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] : ChartedSpace H (ULift.{w} X) where
  atlas := Set.range fun x : ULift.{w} X =>
    (Homeomorph.ulift.toOpenPartialHomeomorph).trans (chartAt H x.down)
  chartAt x := (Homeomorph.ulift.toOpenPartialHomeomorph).trans (chartAt H x.down)
  mem_chart_source x := by simp; exact mem_chart_source H x.down
  chart_mem_atlas x := ⟨x, rfl⟩

instance ulSC {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (ULift X) :=
  Topology.IsEmbedding.uliftDown.isInducing.secondCountableTopology

def one' : S := ⟨1, by simp⟩
def mone' : S := ⟨-1, by simp⟩

lemma pre (v : S) : IsPreconnected ({v}ᶜ : Set S) := by
  have hv : ‖(v : ℂ)‖ = 1 := norm_eq_of_mem_sphere v
  have := (isPreconnected_univ (α := (ℝ ∙ (v : ℂ))ᗮ)).image (stereographic hv).symm
    (by rw [← stereographic_target hv]; exact (stereographic hv).continuousOn_symm)
  rw [← stereographic_target hv, OpenPartialHomeomorph.symm_image_target_eq_source,
    stereographic_source] at this
  exact this

def Uc (k : ULift.{v} Bool) : Opens (ULift.{u} S) :=
  ⟨ULift.down ⁻¹' ({if k.down then mone' else one'}ᶜ),
    isOpen_compl_singleton.preimage continuous_uliftDown⟩

lemma mem_Uc (k : ULift.{v} Bool) (x : ULift.{u} S) :
    x ∈ Uc k ↔ x.down ≠ (if k.down then mone' else one') := Iff.rfl

lemma one_ne_mone : one' ≠ mone' := by
  intro h
  have := congrArg (fun z : S => (z : ℂ).re) h
  norm_num [one', mone'] at this

lemma Uc_cover : IsOpenCover (Uc.{u, v}) := by
  rw [IsOpenCover, eq_top_iff]
  intro x _
  rw [Opens.mem_iSup]
  by_cases h : x.down = one'
  · refine ⟨⟨true⟩, ?_⟩
    rw [mem_Uc]; simp only [if_true]; rw [h]; exact one_ne_mone
  · exact ⟨⟨false⟩, h⟩

lemma pre_Uc (k : ULift.{v} Bool) : IsPreconnected (Uc k : Set (ULift.{u} S)) := by
  have := (pre (if k.down then mone' else one')).image ULift.up.{u}
    continuous_uliftUp.continuousOn
  convert this using 1
  ext x
  constructor
  · intro hx; exact ⟨x.down, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact hy

lemma im_ne (z : S) (h1 : z ≠ one') (h2 : z ≠ mone') : (z : ℂ).im ≠ 0 := by
  intro him
  have hz : (z : ℂ) = ((z : ℂ).re : ℂ) := Complex.ext rfl (by simp [him])
  have hn := norm_eq_of_mem_sphere z
  rw [hz, Complex.norm_real, Real.norm_eq_abs] at hn
  rcases (abs_eq zero_le_one).1 hn with h | h
  · exact h1 (Subtype.ext (by rw [hz, h]; simp [one']))
  · exact h2 (Subtype.ext (by rw [hz, h]; simp [mone']))

noncomputable def ee (k : ULift.{v} Bool) : ℤ := if k.down then 1 else 0
noncomputable def ss (x : ULift.{u} S) : ℤ := if 0 < ((x.down : S) : ℂ).im then 1 else 0

lemma ss_lc (k l : ULift.{v} Bool) (hkl : k ≠ l) :
    IsLocallyConstant fun x : ↥(Uc.{u, v} k ⊓ Uc l) => ss x.1 := by
  have hx : ∀ x : ↥(Uc.{u, v} k ⊓ Uc l), ((x.1.down : S) : ℂ).im ≠ 0 := by
    intro x
    have h := x.2
    obtain ⟨hk0, hl0⟩ := h
    have hk : x.1 ∈ Uc k := hk0
    have hl : x.1 ∈ Uc l := hl0
    rw [mem_Uc] at hk hl
    rcases k with ⟨_ | _⟩ <;> rcases l with ⟨_ | _⟩
    · exact absurd rfl hkl
    · exact im_ne _ hk hl
    · exact im_ne _ hl hk
    · exact absurd rfl hkl
  let F : ↥(Uc.{u, v} k ⊓ Uc l) → ℝ := fun y => ((y.1.down : S) : ℂ).im
  have hF : Continuous F := Complex.continuous_im.comp
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  rcases lt_or_gt_of_ne (hx x) with h | h
  · filter_upwards [(hF.isOpen_preimage _ isOpen_Iio).mem_nhds (show F x ∈ Set.Iio 0 from h)]
      with y hy
    simp only [ss]
    rw [if_neg (not_lt.2 (le_of_lt hy)), if_neg (not_lt.2 (le_of_lt h))]
  · filter_upwards [(hF.isOpen_preimage _ isOpen_Ioi).mem_nhds (show F x ∈ Set.Ioi 0 from h)]
      with y hy
    simp only [ss]
    rw [if_pos (show (0:ℝ) < F y from hy), if_pos h]

noncomputable def cv (k l : ULift.{v} Bool) : LocallyConstant ↥(Uc.{u, v} k ⊓ Uc l) ℤ :=
  ⟨fun x => (ee l - ee k) * ss x.1, by
    by_cases hkl : k = l
    · subst hkl; simp only [sub_self, zero_mul]; exact IsLocallyConstant.const 0
    · exact (ss_lc k l hkl).comp (fun t => (ee l - ee k) * t)⟩

noncomputable def cyc : CechOneCocycle (Uc.{u, v}) ℤ where
  value := cv
  cocycle i j k x hi hj hk := by
    show (ee j - ee i) * ss x + (ee k - ee j) * ss x = (ee k - ee i) * ss x
    ring

def pI : ULift.{u} S := ⟨⟨Complex.I, by simp⟩⟩
def qI : ULift.{u} S := ⟨⟨-Complex.I, by simp⟩⟩

lemma ne_of_im {z w : S} (h : (z : ℂ).im ≠ (w : ℂ).im) : z ≠ w := fun e => h (by rw [e])

lemma pI_mem (k : ULift.{v} Bool) : pI.{u} ∈ Uc.{u, v} k := by
  rw [mem_Uc]; rcases k with ⟨_ | _⟩
  · exact ne_of_im (by simp [pI, one'])
  · exact ne_of_im (by simp [pI, mone'])

lemma qI_mem (k : ULift.{v} Bool) : qI.{u} ∈ Uc.{u, v} k := by
  rw [mem_Uc]; rcases k with ⟨_ | _⟩
  · exact ne_of_im (by simp [qI, one'])
  · exact ne_of_im (by simp [qI, mone'])

end OMA.Disp386868

open OMA.Disp386868 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386868.main) := by
  intro h
  obtain ⟨κ, V, hV, r, hr, b, hb⟩ := h 1 (ULift S) (ULift Bool) Uc Uc_cover cyc
  refine no_refine cyc V hV r hr b hb ⟨false⟩ ⟨true⟩ (pre_Uc _) (pre_Uc _) pI qI
    (pI_mem _) (pI_mem _) (qI_mem _) (qI_mem _) ?_
  show (((ee ⟨true⟩ - ee ⟨false⟩) * ss pI : ℤ) : ZMod 2) ≠ (((ee ⟨true⟩ - ee ⟨false⟩) * ss qI : ℤ) : ZMod 2)
  simp [ee, ss, pI, qI]
