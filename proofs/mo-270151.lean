import OMAStatements.S_mo_270151
import Mathlib

namespace OMA.P_mo_270151
open OMA.S_mo_270151

lemma eval_append {X : Type*} (f : X → ℝ) (μ ν : Molecule X) :
    evalMol f (μ ++ ν) = evalMol f μ + evalMol f ν := by
  induction μ with
  | nil => simp [evalMol]
  | cons a t ih => obtain ⟨c, x⟩ := a; simp [evalMol, ih]; ring

lemma eval_push {X Y : Type*} (f : Y → ℝ) (T : X → Y) (μ : Molecule X) :
    evalMol f (pushMol T μ) = evalMol (fun x => f (T x)) μ := by
  induction μ with
  | nil => simp [evalMol, pushMol]
  | cons a t ih => obtain ⟨c, x⟩ := a; simp [evalMol, pushMol] at ih ⊢; rw [ih]

lemma eval_neg {X : Type*} (f : X → ℝ) (μ : Molecule X) :
    evalMol f (negMol μ) = - evalMol f μ := by
  induction μ with
  | nil => simp [evalMol, negMol]
  | cons a t ih => obtain ⟨c, x⟩ := a; simp [evalMol, negMol] at ih ⊢; rw [ih]; ring

lemma eval_lin {X : Type*} (f g : X → ℝ) (a b : ℝ) (μ : Molecule X) :
    evalMol (fun x => a * f x + b * g x) μ = a * evalMol f μ + b * evalMol g μ := by
  induction μ with
  | nil => simp [evalMol]
  | cons p t ih => obtain ⟨c, x⟩ := p; simp only [evalMol, ih]; ring

lemma eval_smul {X : Type*} (f : X → ℝ) (a : ℝ) (μ : Molecule X) :
    evalMol (fun x => a * f x) μ = a * evalMol f μ := by
  induction μ with
  | nil => simp [evalMol]
  | cons p t ih => obtain ⟨c, x⟩ := p; simp only [evalMol, ih]; ring

lemma eval_zero {X : Type*} (μ : Molecule X) : evalMol (fun _ => (0 : ℝ)) μ = 0 := by
  have := eval_lin (fun _ => (0:ℝ)) (fun _ => (0:ℝ)) 0 0 μ
  simpa using this

lemma eval_ext {X : Type*} (f g : X → ℝ) (h : ∀ x, f x = g x) (μ : Molecule X) :
    evalMol f μ = evalMol g μ := by
  have : f = g := funext h
  rw [this]

lemma lip_fst {X₁ X₂ : Type*} (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
    (g : X₁ → ℝ) (hg : IsLip0Unit M₁ g) : IsLip0Unit (prodMaxMetric M₁ M₂) (fun z => g z.1) := by
  refine ⟨hg.1, fun x y => ?_⟩
  exact le_trans (hg.2 x.1 y.1) (le_max_left _ _)

lemma lip_snd {X₁ X₂ : Type*} (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
    (g : X₂ → ℝ) (hg : IsLip0Unit M₂ g) : IsLip0Unit (prodMaxMetric M₁ M₂) (fun z => g z.2) := by
  refine ⟨hg.1, fun x y => ?_⟩
  exact le_trans (hg.2 x.2 y.2) (le_max_right _ _)

lemma lip_incl₁ {X₁ X₂ : Type*} (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
    (f : X₁ × X₂ → ℝ) (hf : IsLip0Unit (prodMaxMetric M₁ M₂) f) :
    IsLip0Unit M₁ (fun x => f (incl₁ M₂ x)) := by
  refine ⟨hf.1, fun x y => ?_⟩
  have := hf.2 (incl₁ M₂ x) (incl₁ M₂ y)
  simp only [prodMaxMetric, incl₁, M₂.dist_self] at this
  rwa [max_eq_left (M₁.dist_nonneg x y)] at this

lemma lip_incl₂ {X₁ X₂ : Type*} (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
    (f : X₁ × X₂ → ℝ) (hf : IsLip0Unit (prodMaxMetric M₁ M₂) f) :
    IsLip0Unit M₂ (fun x => f (incl₂ M₁ x)) := by
  refine ⟨hf.1, fun x y => ?_⟩
  have := hf.2 (incl₂ M₁ x) (incl₂ M₁ y)
  simp only [prodMaxMetric, incl₂, M₁.dist_self] at this
  rwa [max_eq_right (M₂.dist_nonneg x y)] at this

lemma lip_comb {X₁ X₂ : Type*} (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
    (f₁ : X₁ → ℝ) (f₂ : X₂ → ℝ) (h₁ : IsLip0Unit M₁ f₁) (h₂ : IsLip0Unit M₂ f₂)
    (e₁ e₂ : ℝ) (he₁ : |e₁| ≤ 1) (he₂ : |e₂| ≤ 1) :
    IsLip0Unit (prodMaxMetric M₁ M₂) (fun z => e₁ / 2 * f₁ z.1 + e₂ / 2 * f₂ z.2) := by
  refine ⟨by simp [prodMaxMetric, h₁.1, h₂.1], fun x y => ?_⟩
  simp only [prodMaxMetric]
  have a1 := h₁.2 x.1 y.1
  have a2 := h₂.2 x.2 y.2
  have k1 : |e₁ / 2 * f₁ x.1 - e₁ / 2 * f₁ y.1| ≤ M₁.dist x.1 y.1 / 2 := by
    rw [← mul_sub, abs_mul, abs_div]
    have : |e₁| / |(2:ℝ)| ≤ 1 / 2 := by rw [abs_two]; linarith
    calc |e₁| / |(2:ℝ)| * |f₁ x.1 - f₁ y.1| ≤ 1 / 2 * M₁.dist x.1 y.1 :=
          mul_le_mul this a1 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have k2 : |e₂ / 2 * f₂ x.2 - e₂ / 2 * f₂ y.2| ≤ M₂.dist x.2 y.2 / 2 := by
    rw [← mul_sub, abs_mul, abs_div]
    have : |e₂| / |(2:ℝ)| ≤ 1 / 2 := by rw [abs_two]; linarith
    calc |e₂| / |(2:ℝ)| * |f₂ x.2 - f₂ y.2| ≤ 1 / 2 * M₂.dist x.2 y.2 :=
          mul_le_mul this a2 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have := abs_add_le (e₁ / 2 * f₁ x.1 - e₁ / 2 * f₁ y.1) (e₂ / 2 * f₂ x.2 - e₂ / 2 * f₂ y.2)
  have m1 := le_max_left (M₁.dist x.1 y.1) (M₂.dist x.2 y.2)
  have m2 := le_max_right (M₁.dist x.1 y.1) (M₂.dist x.2 y.2)
  calc _ = |(e₁ / 2 * f₁ x.1 - e₁ / 2 * f₁ y.1) + (e₂ / 2 * f₂ x.2 - e₂ / 2 * f₂ y.2)| := by
        congr 1; ring
    _ ≤ _ := by linarith

lemma dist_base_lip {X : Type*} (M : PointedMetric X) (a b : X) :
    |M.dist a M.base - M.dist b M.base| ≤ M.dist a b := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [M.dist_triangle a b M.base]
  · linarith [M.dist_triangle b a M.base, M.dist_symm a b]

end OMA.P_mo_270151

open OMA.S_mo_270151 OMA.P_mo_270151 in
/-- Elementary test-function arguments: distance-to-a-point functions, compositions with
projections/inclusions, signed half-sums, and the min of distances to the base points. -/
theorem OMA.solution : type_of% @OMA.S_mo_270151.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1a
    intro X M x y
    refine ⟨fun f hf => ?_, fun K' hK => ?_⟩
    · simp only [evalMol]
      have := hf.2 x y
      calc |1 * f x + (-1 * f y + 0)| = |f x - f y| := by congr 1; ring
        _ ≤ _ := this
    · have hl : IsLip0Unit M (fun z => M.dist z y - M.dist M.base y) := by
        refine ⟨by simp, fun a b => ?_⟩
        rw [abs_sub_le_iff]
        constructor
        · linarith [M.dist_triangle a b y]
        · linarith [M.dist_triangle b a y, M.dist_symm a b]
      have := hK _ hl
      simp only [evalMol, M.dist_self] at this
      calc M.dist x y = |1 * (M.dist x y - M.dist M.base y) + (-1 * (0 - M.dist M.base y) + 0)| := by
            rw [abs_of_nonneg] <;> nlinarith [M.dist_nonneg x y]
        _ ≤ K' := this
  · -- Part 1b
    intro X Y MX MY T C hC hT hL μ K hK f hf
    rw [eval_push]
    rcases eq_or_lt_of_le hC with h0 | hpos
    · subst h0
      have hz : ∀ x, f (T x) = 0 := by
        intro x
        have := hf.2 (T x) (T MX.base)
        rw [hT, hf.1, sub_zero] at this
        have h2 := hL x MX.base
        rw [hT, zero_mul] at h2
        have := MY.dist_nonneg (T x) MY.base
        have h3 : |f (T x)| ≤ 0 := by linarith
        exact abs_nonpos_iff.mp h3
      rw [eval_ext _ (fun _ => (0:ℝ)) hz, eval_zero]
      have := hK (fun _ => 0) ⟨rfl, fun _ _ => by simp [MX.dist_nonneg]⟩
      rw [eval_zero] at this
      simp
    · have hl : IsLip0Unit MX (fun x => C⁻¹ * f (T x) + 0 * f (T x)) := by
        refine ⟨by simp [hT, hf.1], fun a b => ?_⟩
        have h1 := hf.2 (T a) (T b)
        have h2 := hL a b
        calc |C⁻¹ * f (T a) + 0 * f (T a) - (C⁻¹ * f (T b) + 0 * f (T b))|
            = C⁻¹ * |f (T a) - f (T b)| := by
              rw [show C⁻¹ * f (T a) + 0 * f (T a) - (C⁻¹ * f (T b) + 0 * f (T b))
                = C⁻¹ * (f (T a) - f (T b)) by ring, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
          _ ≤ C⁻¹ * (C * MX.dist a b) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hC)
          _ = MX.dist a b := by field_simp
      have := hK _ hl
      rw [eval_lin] at this
      have e : evalMol (fun x => f (T x)) μ = C * (C⁻¹ * evalMol (fun x => f (T x)) μ +
          0 * evalMol (fun x => f (T x)) μ) := by
        rw [zero_mul, add_zero, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      rw [e, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left this hC
  · -- Part 2
    intro X₁ X₂ M₁ M₂
    dsimp only
    refine ⟨fun μ₁ K => ⟨fun h f hf => ?_, fun h g hg => ?_⟩,
      fun μ₂ K => ⟨fun h f hf => ?_, fun h g hg => ?_⟩, fun μ => ?_, fun μ K h f hf => ?_,
      fun μ K h f hf => ?_⟩
    · rw [eval_push]; exact h _ (lip_incl₁ M₁ M₂ f hf)
    · have := h _ (lip_fst M₁ M₂ g hg)
      rwa [eval_push] at this
    · rw [eval_push]; exact h _ (lip_incl₂ M₁ M₂ f hf)
    · have := h _ (lip_snd M₁ M₂ g hg)
      rwa [eval_push] at this
    · simp [pushMol, List.map_map, Function.comp_def, incl₁]
    · rw [eval_push, eval_push]
      exact h _ (lip_fst M₁ M₂ _ (lip_incl₁ M₁ M₂ f hf))
    · rw [eval_push, eval_push]
      exact h _ (lip_snd M₁ M₂ _ (lip_incl₂ M₁ M₂ f hf))
  · -- Part 3
    intro X₁ X₂ M₁ M₂ μ₁ μ₂ K₁ K₂
    dsimp only
    refine ⟨fun h₁ h₂ f hf => ?_, fun K hK f₁ f₂ hf₁ hf₂ => ?_⟩
    · simp only [addMol]
      rw [eval_append, eval_push, eval_push]
      have a := h₁ _ (lip_incl₁ M₁ M₂ f hf)
      have b := h₂ _ (lip_incl₂ M₁ M₂ f hf)
      exact (abs_add_le _ _).trans (add_le_add a b)
    · have key : ∀ e₁ e₂ : ℝ, |e₁| ≤ 1 → |e₂| ≤ 1 →
          |e₁ / 2 * evalMol f₁ μ₁ + e₂ / 2 * evalMol f₂ μ₂| ≤ K := by
        intro e₁ e₂ he₁ he₂
        have := hK _ (lip_comb M₁ M₂ f₁ f₂ hf₁ hf₂ e₁ e₂ he₁ he₂)
        simp only [addMol] at this
        rw [eval_append, eval_push, eval_push] at this
        simp only [incl₁, incl₂, hf₁.1, hf₂.1, mul_zero, add_zero, zero_add] at this
        rwa [eval_smul f₁, eval_smul f₂] at this
      have k1 := key 1 1 (by norm_num) (by norm_num)
      have k2 := key 1 (-1) (by norm_num) (by norm_num)
      have k3 := key (-1) 1 (by norm_num) (by norm_num)
      have k4 := key (-1) (-1) (by norm_num) (by norm_num)
      rw [abs_le] at k1 k2 k3 k4
      rcases abs_cases (evalMol f₁ μ₁) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        rcases abs_cases (evalMol f₂ μ₂) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
        · rw [ha, hb]; linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
  · -- Part 3 sharpness
    dsimp only
    have hd : ∀ a b : Bool × Bool, (prodMaxMetric twoPointMetric twoPointMetric).dist a b =
        if a = b then 0 else 1 := by
      intro a b
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [prodMaxMetric, twoPointMetric]
    have hb : (prodMaxMetric twoPointMetric twoPointMetric).base = (false, false) := rfl
    have htb : twoPointMetric.base = false := rfl
    have l1 : IsLip0Unit (prodMaxMetric twoPointMetric twoPointMetric)
        (fun z => if z = (true, false) then 1 else 0) := by
      refine ⟨by rw [hb]; simp, fun a b => ?_⟩
      rw [hd]
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp
    have l2 : IsLip0Unit (prodMaxMetric twoPointMetric twoPointMetric)
        (fun z => if z = (false, false) then 0 else 1) := by
      refine ⟨by rw [hb]; simp, fun a b => ?_⟩
      rw [hd]
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp
    refine ⟨⟨fun f hf => ?_, fun K' hK => ?_⟩, ⟨fun f hf => ?_, fun K' hK => ?_⟩⟩
    · simp only [addMol, pushMol, incl₁, incl₂, List.map, List.cons_append, List.nil_append, evalMol, htb]
      have := hf.2 (true, false) (false, true)
      rw [hd] at this
      calc _ = |f (true, false) - f (false, true)| := by congr 1; ring
        _ ≤ _ := by simpa using this
    · have := hK _ l1
      simp only [addMol, pushMol, incl₁, incl₂, List.map, List.cons_append, List.nil_append,
        evalMol] at this
      simpa [twoPointMetric] using this
    · simp only [addMol, pushMol, incl₁, incl₂, List.map, List.cons_append, List.nil_append, evalMol]
      have h1 := hf.2 (true, false) (false, false)
      have h2 := hf.2 (false, true) (false, false)
      rw [hd] at h1 h2
      have h0 : f (false, false) = 0 := hf.1
      simp only [twoPointMetric, h0] at h1 h2 ⊢
      simp at h1 h2 ⊢
      calc _ ≤ |f (true, false)| + |f (false, true)| := abs_add_le _ _
        _ ≤ 2 := by linarith
    · have := hK _ l2
      simp only [addMol, pushMol, incl₁, incl₂, List.map, List.cons_append, List.nil_append,
        evalMol] at this
      simp [twoPointMetric] at this
      norm_num at this
      linarith
  · -- Part 4
    intro X₁ X₂ M₁ M₂ x₁ x₂ μ₁ μ₂ K
    dsimp only
    intro h
    have hl : IsLip0Unit (prodMaxMetric M₁ M₂)
        (fun z => min (M₁.dist z.1 M₁.base) (M₂.dist z.2 M₂.base)) := by
      refine ⟨by simp [prodMaxMetric, M₁.dist_self, M₂.dist_self], fun a b => ?_⟩
      simp only [prodMaxMetric]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      exact max_le_max (dist_base_lip M₁ _ _) (dist_base_lip M₂ _ _)
    have := h _ hl
    simp only [addMol] at this
    rw [eval_append, eval_neg, eval_append, eval_push, eval_push] at this
    have z1 : ∀ a : X₁, min (M₁.dist (incl₁ M₂ a).1 M₁.base) (M₂.dist (incl₁ M₂ a).2 M₂.base) = 0 := by
      intro a
      simp only [incl₁, M₂.dist_self]
      exact min_eq_right (M₁.dist_nonneg _ _)
    have z2 : ∀ a : X₂, min (M₁.dist (incl₂ M₁ a).1 M₁.base) (M₂.dist (incl₂ M₁ a).2 M₂.base) = 0 := by
      intro a
      simp only [incl₂, M₁.dist_self]
      exact min_eq_left (M₂.dist_nonneg _ _)
    rw [eval_ext _ _ z1, eval_ext _ _ z2, eval_zero, eval_zero] at this
    simp only [evalMol] at this
    have hn : 0 ≤ min (M₁.dist x₁ M₁.base) (M₂.dist x₂ M₂.base) :=
      le_min (M₁.dist_nonneg _ _) (M₂.dist_nonneg _ _)
    calc _ = |1 * min (M₁.dist (x₁, x₂).1 M₁.base) (M₂.dist (x₁, x₂).2 M₂.base) + 0 + -(0 + 0)| := by
          rw [abs_of_nonneg] <;> simp; exact ⟨M₁.dist_nonneg _ _, M₂.dist_nonneg _ _⟩
      _ ≤ K := this
