import OMAStatements.S_mo_420403
import Mathlib

namespace OMA.P_mo_420403
open OMA.S_mo_420403

variable {I Z G : Type} [AddCommGroup Z] [Group G]

lemma prod (ι : Z → G) (hι : IsCentralKernel ι) (g : I → I → G) (α : I → I → I → Z)
    (hg : HasLiftingObstruction ι g α) (x y : Z) (i j k : I) :
    (ι x * g i j) * (ι y * g j k) = ι (x + y + α i j k) * g i k := by
  obtain ⟨hadd, hinj, hc⟩ := hι
  calc (ι x * g i j) * (ι y * g j k) = ι x * ((g i j * ι y) * g j k) := by simp only [mul_assoc]
    _ = ι x * ((ι y * g i j) * g j k) := by rw [hc y (g i j)]
    _ = ι x * ι y * (g i j * g j k) := by simp only [mul_assoc]
    _ = ι x * ι y * (ι (α i j k) * g i k) := by rw [hg i j k]
    _ = ι (x + y + α i j k) * g i k := by rw [hadd, hadd]; simp only [mul_assoc]

lemma cancel (ι : Z → G) (hι : IsCentralKernel ι) (a b : Z) (x : G) (h : ι a * x = ι b * x) :
    a = b := hι.2.1 _ _ (mul_right_cancel h)

lemma cocycle (ι : Z → G) (hι : IsCentralKernel ι) (g : I → I → G) (α : I → I → I → Z)
    (hg : HasLiftingObstruction ι g α) (i j k l : I) : cechDiff2 α i j k l = 0 := by
  have hadd := hι.1
  have hc := hι.2.2
  have e1 : (g i j * g j k) * g k l = ι (α i j k + α i k l) * g i l := by
    rw [hg i j k, mul_assoc, hg i k l, ← mul_assoc, ← hadd]
  have e2 : g i j * (g j k * g k l) = ι (α j k l + α i j l) * g i l := by
    rw [hg j k l, ← mul_assoc, ← hc (α j k l) (g i j), mul_assoc, hg i j l, ← mul_assoc, ← hadd]
  rw [mul_assoc, e2] at e1
  have H := cancel ι hι _ _ _ e1
  unfold cechDiff2
  rw [show α j k l - α i k l + α i j l - α i j k = (α j k l + α i j l) - (α i j k + α i k l) by abel,
    H, sub_self]

lemma T (h2 : ∀ z : Z, z + z = 0) (z x y : Z) : z - x - y = y - z + x := by
  have e : (z - x - y) - (y - z + x) = (z - x - y) + (z - x - y) := by abel
  rw [← sub_eq_zero, e, h2]

lemma two (h2 : ∀ z : Z, z + z = 0) (a b x y z : Z) :
    (x + y + a = b + z) ↔ (a - b = y - z + x) := by
  constructor
  · intro E
    rw [← T h2 z x y]
    have ha : a = (b + z) - (x + y) := by rw [← E]; abel
    rw [ha]; abel
  · intro F
    rw [← T h2 z x y] at F
    have : a = z - x - y + b := sub_eq_iff_eq_add.mp F
    rw [this]; abel

end OMA.P_mo_420403

open OMA.S_mo_420403 OMA.P_mo_420403 in
/-- Central injective kernel: products of twisted transition functions collapse to one kernel element, so every clause is an identity in the abelian group Z after cancelling; the 2-torsion clauses use -z = z. -/
theorem OMA.solution : type_of% @OMA.S_mo_420403.main := by
  intro I Z G₁ G₂ _ _ _ ι₁ ι₂ g h α β h1 h2 hg hh
  refine ⟨⟨cocycle ι₁ h1 g α hg, cocycle ι₂ h2 h β hh, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c i j k l
    simp only [cechDiff2, cechDiff1]; abel
  · intro c
    refine ⟨?_, ⟨c, fun i j k => by simp⟩⟩
    intro i j k
    change (ι₁ (c i j) * g i j) * (ι₁ (c j k) * g j k) =
      ι₁ (α i j k + cechDiff1 c i j k) * (ι₁ (c i k) * g i k)
    rw [prod ι₁ h1 g α hg, ← mul_assoc, ← h1.1]
    congr 2
    unfold cechDiff1; abel
  · exact ⟨fun _ _ => 0, fun i j k => by simp [cechDiff1]⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => -c i j, fun i j k => ?_⟩
    have := hc i j k
    simp only [cechDiff1] at this ⊢
    rw [← neg_sub (α i j k) (β i j k), this]; abel
  · rintro γ ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨fun i j => c i j + c' i j, fun i j k => ?_⟩
    have e1 := hc i j k
    have e2 := hc' i j k
    simp only [cechDiff1] at e1 e2 ⊢
    rw [← sub_add_sub_cancel (α i j k) (β i j k) (γ i j k), e1, e2]; abel
  · intro ht
    constructor
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ?_⟩
      obtain ⟨d, e1, e2⟩ := hε i j k
      rw [hh i j k] at e2
      have hd : β i j k = d := cancel ι₂ h2 _ _ _ e2
      subst hd
      rw [prod ι₁ h1 g α hg, ← mul_assoc, ← h1.1] at e1
      have E := cancel ι₁ h1 _ _ _ e1
      unfold cechDiff1
      exact (two ht _ _ _ _ _).mp E
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i j k => ⟨β i j k, ?_, hh i j k⟩⟩
      have E := hc i j k
      unfold cechDiff1 at E
      rw [prod ι₁ h1 g α hg, ← mul_assoc, ← h1.1, (two ht _ _ _ _ _).mpr E]
  · intro ht
    constructor
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ?_⟩
      have e1 := hε i j k
      rw [prod ι₁ h1 g α hg] at e1
      have E := cancel ι₁ h1 _ _ _ e1
      unfold cechDiff1
      exact (two ht _ _ _ _ _).mp (by rw [E, zero_add])
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i j k => ?_⟩
      have E := hc i j k
      unfold cechDiff1 at E
      have E' := (two ht _ _ _ _ _).mpr E
      rw [prod ι₁ h1 g α hg, E', zero_add]
