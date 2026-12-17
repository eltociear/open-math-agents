import OMAStatements.S_mo_178061
import Mathlib

namespace OMA.P_mo_178061
open OMA.S_mo_178061

lemma sumFin_eq : ∀ (m : Nat) (f : Fin m → Int), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | m + 1, f => by
    rw [sumFin, sumFin_eq m, Fin.sum_univ_succ]

lemma abel_one {G : Type} (gr : Grp G) (hc : ∀ a b, gr.mul a b = gr.mul b a) (a : G) :
    gr.mul a (gr.inv a) = gr.one := by
  rw [hc]; exact gr.inv_mul a

lemma abel_derived {G : Type} (gr : Grp G) (hc : ∀ a b, gr.mul a b = gr.mul b a)
    (H : G → Prop) (x : G) (hx : DerivedStep gr H x) : x = gr.one := by
  induction hx with
  | one => rfl
  | comm _ _ =>
    rename_i a b _ _
    simp only [OMA.S_mo_178061.comm]
    rw [hc a b, gr.mul_assoc b a, abel_one gr hc a, hc b gr.one, gr.one_mul, abel_one gr hc b]
  | mul _ _ ihx ihy => rw [ihx, ihy, gr.one_mul]
  | inv _ ih =>
    rw [ih]
    calc gr.inv gr.one = gr.mul gr.one (gr.inv gr.one) := (gr.one_mul _).symm
      _ = gr.one := abel_one gr hc _

lemma s3_comm_fst : ∀ a b : Bool × Fin 3, (comm s3Grp a b).1 = false := by decide
lemma s3_mul_fst : ∀ a b : Bool × Fin 3, a.1 = false → b.1 = false → (s3Grp.mul a b).1 = false := by
  decide
lemma s3_inv_fst : ∀ a : Bool × Fin 3, a.1 = false → (s3Grp.inv a).1 = false := by decide
lemma s3_comm_rot : ∀ a b : Bool × Fin 3, a.1 = false → b.1 = false → comm s3Grp a b = s3Grp.one := by
  decide
lemma s3_mul_one : s3Grp.mul s3Grp.one s3Grp.one = s3Grp.one := by decide
lemma s3_inv_one : s3Grp.inv s3Grp.one = s3Grp.one := by decide

lemma s3_d1 (H : Bool × Fin 3 → Prop) (x : Bool × Fin 3) (hx : DerivedStep s3Grp H x) :
    x.1 = false := by
  induction hx with
  | one => rfl
  | comm _ _ => exact s3_comm_fst _ _
  | mul _ _ ihx ihy => exact s3_mul_fst _ _ ihx ihy
  | inv _ ih => exact s3_inv_fst _ ih

lemma s3_d2 (H : Bool × Fin 3 → Prop) (hH : ∀ x, H x → x.1 = false) (x : Bool × Fin 3)
    (hx : DerivedStep s3Grp H x) : x = s3Grp.one := by
  induction hx with
  | one => rfl
  | comm ha hb => exact s3_comm_rot _ _ (hH _ ha) (hH _ hb)
  | mul _ _ ihx ihy => rw [ihx, ihy, s3_mul_one]
  | inv _ ih => rw [ih, s3_inv_one]

end OMA.P_mo_178061

open OMA.S_mo_178061 OMA.P_mo_178061 in
/-- Mod-2 involution sum, Finset-linearity of degree, explicit Gaussian point, and DerivedStep induction with decide on S3. -/
theorem OMA.solution : type_of% @OMA.S_mo_178061.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m σ D hσ hfree hD
    have h2 : ((∑ i, D i : Int) : ZMod 2) = 0 := by
      push_cast
      refine Finset.sum_involution (fun i _ => σ i) ?_ ?_ (fun i _ => Finset.mem_univ _) ?_
      · intro i _
        rw [hD]
        have : ((D i : Int) : ZMod 2) + (D i : ZMod 2) = ((2 * D i : Int) : ZMod 2) := by push_cast; ring
        rw [this, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨D i, by push_cast; ring⟩]
      · intro i _ _; exact hfree i
      · intro i _; exact hσ i
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2
    exact ⟨k, by rw [sumFin_eq]; exact_mod_cast hk⟩
  · intro m P h0 hadd hneg hdeg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro D
      have : divAdd D (divNeg D) = fun _ => 0 := by funext i; simp [divAdd, divNeg]
      simp only [LinEquiv, this, h0]
    · intro D₁ D₂ h
      have := hneg _ h
      have e : divNeg (divAdd D₁ (divNeg D₂)) = divAdd D₂ (divNeg D₁) := by
        funext i; simp [divAdd, divNeg]; try ring
      simp only [LinEquiv]; rw [← e]; exact this
    · intro D₁ D₂ D₃ h1 h2
      have := hadd _ _ h1 h2
      have e : divAdd (divAdd D₁ (divNeg D₂)) (divAdd D₂ (divNeg D₃)) = divAdd D₁ (divNeg D₃) := by
        funext i; simp [divAdd, divNeg]
      simp only [LinEquiv]; rw [← e]; exact this
    · intro D₁ D₂ h
      have := hdeg _ h
      rw [sumFin_eq] at this ⊢
      rw [sumFin_eq]
      simp only [divAdd, divNeg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
      linarith
  · refine ⟨?_, ?_⟩
    · intro x y z h
      have hx : x * x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
      have hy : y * y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
      have hz : z * z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
      exact ⟨mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy, mul_self_eq_zero.mp hz⟩
    · refine ⟨(1, 0), (0, 1), (0, 0), ?_, ?_, ?_, ?_⟩ <;> simp [gAdd, gMul, gConj]
  · refine ⟨fun gr hc x hx => abel_derived gr hc _ x hx, ?_, ?_, ?_⟩
    · intro x hx
      exact abel_derived z2Grp (fun a b => by cases a <;> cases b <;> rfl) _ x hx
    · refine ⟨comm s3Grp (true, 0) (false, 1), DerivedStep.comm trivial trivial, by decide⟩
    · intro x hx
      exact s3_d2 _ (fun y hy => s3_d1 _ y hy) x hx
