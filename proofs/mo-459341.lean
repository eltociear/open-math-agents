import OMAStatements.S_mo_459341
import Mathlib

namespace OMA.P_mo_459341
open OMA.S_mo_459341

lemma az (K : FieldData) (a : K.Carrier) : K.add a K.zero = a :=
  (K.add_comm a K.zero).trans (K.zero_add a)

lemma mz (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have na : ∀ a : K.Carrier, K.add (K.neg a) a = K.zero :=
    fun a => (K.add_comm _ a).trans (K.add_neg a)
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, az]
  have h2 := congrArg (fun t => K.add (K.neg (K.mul a K.zero)) t) h1
  rw [← K.add_assoc, ← K.add_assoc, na, K.zero_add, K.zero_add] at h2
  exact h2

instance instR (K : FieldData) : CommRing K.Carrier where
  add := K.add
  add_assoc := K.add_assoc
  zero := K.zero
  zero_add := K.zero_add
  add_zero := az K
  nsmul n a := Nat.rec K.zero (fun _ x => K.add x a) n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := K.neg
  zsmul z a := match z with
    | Int.ofNat n => Nat.rec K.zero (fun _ x => K.add x a) n
    | Int.negSucc n => K.neg (Nat.rec K.zero (fun _ x => K.add x a) (n + 1))
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := (K.add_comm (K.neg a) a).trans (K.add_neg a)
  add_comm := K.add_comm
  mul := K.mul
  left_distrib := K.left_distrib
  right_distrib a b c := by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  zero_mul a := (K.mul_comm K.zero a).trans (mz K a)
  mul_zero := mz K
  mul_assoc := K.mul_assoc
  one := K.one
  one_mul := K.one_mul
  mul_one a := (K.mul_comm a K.one).trans (K.one_mul a)
  npow n a := Nat.rec K.one (fun _ x => K.mul x a) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast n := Nat.rec K.zero (fun _ x => K.add x K.one) n
  natCast_zero := rfl
  natCast_succ _ := rfl
  intCast z := match z with
    | Int.ofNat n => Nat.rec K.zero (fun _ x => K.add x K.one) n
    | Int.negSucc n => K.neg (Nat.rec K.zero (fun _ x => K.add x K.one) (n + 1))
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl
  mul_comm := K.mul_comm

section
variable (K : FieldData)
lemma eadd (a b : K.Carrier) : K.add a b = a + b := rfl
lemma emul (a b : K.Carrier) : K.mul a b = a * b := rfl
lemma eneg (a : K.Carrier) : K.neg a = -a := rfl
lemma e0 : K.zero = (0 : K.Carrier) := rfl
lemma e1 : K.one = (1 : K.Carrier) := rfl
lemma es (a b : K.Carrier) : K.sub a b = a - b := (sub_eq_add_neg a b).symm

lemma nzd {a b : K.Carrier} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hi : a * K.inv a = 1 := K.mul_inv_cancel a ha
    linear_combination (K.inv a) * h - b * hi

lemma zne : (0 : K.Carrier) ≠ 1 := K.zero_ne_one

lemma mat_ext {A B : Mat2 K} (h1 : A.a = B.a) (h2 : A.b = B.b) (h3 : A.c = B.c)
    (h4 : A.d = B.d) : A = B := by
  cases A; cases B; simp_all

lemma mat_assoc (A B C : Mat2 K) : Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  apply mat_ext <;> simp only [Mat2.mul, eadd, emul] <;> ring

lemma mat_mul_id (A : Mat2 K) : Mat2.mul A (Mat2.id K) = A := by
  apply mat_ext <;> simp only [Mat2.mul, Mat2.id, eadd, emul, e0, e1] <;> ring

lemma hM0 (lam : K.Carrier) : (hypergeomLS K lam).M0.mat = ⟨K.one, K.one, K.zero, K.one⟩ := rfl
lemma hM1 (lam : K.Carrier) : (hypergeomLS K lam).M1.mat = ⟨K.one, K.zero, lam, K.one⟩ := rfl
lemma hMinf (lam : K.Carrier) :
    (hypergeomLS K lam).Minf.mat = ⟨K.one, K.neg K.one, K.neg lam, K.add K.one lam⟩ := rfl

def gid : GL2 K where
  mat := Mat2.id K
  inv := Mat2.id K
  mul_inv := mat_mul_id K _
  inv_mul := mat_mul_id K _

def gdiag (l m : K.Carrier) (hl : l ≠ K.zero) (hm : m ≠ K.zero) : GL2 K where
  mat := ⟨l, K.zero, K.zero, m⟩
  inv := ⟨K.inv l, K.zero, K.zero, K.inv m⟩
  mul_inv := by
    have h1 : l * K.inv l = 1 := K.mul_inv_cancel l hl
    have h2 : m * K.inv m = 1 := K.mul_inv_cancel m hm
    apply mat_ext <;> simp only [Mat2.mul, Mat2.id, eadd, emul, e0, e1]
    · linear_combination h1
    · ring
    · ring
    · linear_combination h2
  inv_mul := by
    have h1 : l * K.inv l = 1 := K.mul_inv_cancel l hl
    have h2 : m * K.inv m = 1 := K.mul_inv_cancel m hm
    apply mat_ext <;> simp only [Mat2.mul, Mat2.id, eadd, emul, e0, e1]
    · linear_combination h1
    · ring
    · ring
    · linear_combination h2

lemma part1 (lam : K.Carrier) (hl : lam ≠ K.zero) :
    IsSL2 (hypergeomLS K lam).M0.mat ∧
      IsSL2 (hypergeomLS K lam).M1.mat ∧
      IsSL2 (hypergeomLS K lam).Minf.mat ∧
      IsUnipotent2 K (hypergeomLS K lam).M0.mat ∧
      IsUnipotent2 K (hypergeomLS K lam).M1.mat ∧
      IsIrreduciblePair K (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat := by
  rw [hM0, hM1, hMinf]
  have hl' : lam ≠ 0 := hl
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [IsSL2, Mat2.det, es, emul, e0, e1]; ring
  · simp only [IsSL2, Mat2.det, es, emul, e0, e1]; ring
  · simp only [IsSL2, Mat2.det, es, emul, eadd, eneg, e0, e1]; ring
  · intro h
    have := congrArg Mat2.b h
    simp only [Mat2.id] at this
    exact zne K this.symm
  · apply mat_ext <;> simp only [Mat2.mul, Mat2.sub, Mat2.add, Mat2.neg, Mat2.id, Mat2.zero,
      eadd, emul, eneg, e0, e1] <;> ring
  · intro h
    have := congrArg Mat2.c h
    simp only [Mat2.id] at this
    exact hl this
  · apply mat_ext <;> simp only [Mat2.mul, Mat2.sub, Mat2.add, Mat2.neg, Mat2.id, Mat2.zero,
      eadd, emul, eneg, e0, e1] <;> ring
  · rintro ⟨x, y, α, β, hxy, h1, h2, h3, h4⟩
    simp only [eadd, emul, e0, e1] at hxy h1 h2 h3 h4
    by_cases hy : y = 0
    · subst hy
      have : lam * x = 0 := by linear_combination h4
      rcases nzd K this with h | h
      · exact hl' h
      · rcases hxy with h' | h'
        · exact h' h
        · exact h' rfl
    · have : (α - 1) * y = 0 := by linear_combination -h2
      rcases nzd K this with h | h
      · exact hy (by linear_combination h1 + x * h)
      · exact hy h

lemma part2 (lam mu : K.Carrier) (hl : lam ≠ K.zero) (hm : mu ≠ K.zero) :
    SameLocalMonodromyAt01 (hypergeomLS K lam) (hypergeomLS K mu) := by
  refine ⟨⟨gid K, ?_⟩, ⟨gdiag K lam mu hl hm, ?_⟩⟩
  · rw [hM0, hM0]
    apply mat_ext <;> simp only [gid, Mat2.mul, Mat2.id, eadd, emul, e0, e1] <;> ring
  · rw [hM1, hM1]
    have h1 : lam * K.inv lam = 1 := K.mul_inv_cancel lam hl
    have h2 : mu * K.inv mu = 1 := K.mul_inv_cancel mu hm
    apply mat_ext <;> simp only [gdiag, Mat2.mul, Mat2.id, eadd, emul, e0, e1]
    · linear_combination h1
    · ring
    · linear_combination mu * h1
    · linear_combination h2

lemma part3 (lam mu : K.Carrier) :
    GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) ↔ lam = mu := by
  constructor
  · rintro ⟨P, h0, h1⟩
    have qp := P.inv_mul
    have pq := P.mul_inv
    have e0' : Mat2.mul P.mat (hypergeomLS K lam).M0.mat =
        Mat2.mul (hypergeomLS K mu).M0.mat P.mat := by
      calc Mat2.mul P.mat (hypergeomLS K lam).M0.mat
          = Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) (Mat2.mul P.inv P.mat) := by
            rw [qp, mat_mul_id]
        _ = Mat2.mul (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) P.inv) P.mat := by
            simp only [mat_assoc]
        _ = _ := by rw [h0]
    have e1' : Mat2.mul P.mat (hypergeomLS K lam).M1.mat =
        Mat2.mul (hypergeomLS K mu).M1.mat P.mat := by
      calc Mat2.mul P.mat (hypergeomLS K lam).M1.mat
          = Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M1.mat) (Mat2.mul P.inv P.mat) := by
            rw [qp, mat_mul_id]
        _ = Mat2.mul (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M1.mat) P.inv) P.mat := by
            simp only [mat_assoc]
        _ = _ := by rw [h1]
    rw [hM0, hM0] at e0'
    rw [hM1, hM1] at e1'
    obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩, pq', _⟩ := P
    have k1 := congrArg Mat2.a e0'
    have k2 := congrArg Mat2.b e0'
    have k3 := congrArg Mat2.c e1'
    have k4 := congrArg Mat2.d pq
    simp only [Mat2.mul, Mat2.id, eadd, emul, e0, e1] at k1 k2 k3 k4
    have hc : c = 0 := by linear_combination -k1
    have had : a - d = 0 := by linear_combination k2
    have hdl : d * lam - mu * a = 0 := by linear_combination k3
    linear_combination h * hdl + h * mu * had + (lam - mu) * f * hc - (lam - mu) * k4
  · rintro rfl
    refine ⟨gid K, ?_, ?_⟩ <;>
      apply mat_ext <;> simp only [gid, hM0, hM1, Mat2.mul, Mat2.id, eadd, emul, e0, e1] <;> ring

end

end OMA.P_mo_459341

open OMA.P_mo_459341 OMA.S_mo_459341 in
/-- Build a CommRing from the FieldData axioms and verify all matrix identities with ring;
global isomorphism forces P to commute with M0, giving lam = mu; F7 facts by evaluation. -/
theorem OMA.solution : type_of% @OMA.S_mo_459341.main := by
  refine ⟨fun K lam hl => part1 K lam hl, fun K lam mu hl hm => part2 K lam mu hl hm,
    fun K lam mu => part3 K lam mu, ?_, ?_, ?_, ?_, ?_⟩
  · intro K χ t hχ
    have hi : χ * K.inv χ = 1 := K.mul_inv_cancel χ hχ
    simp only [CharPolyEval, Mat2.tr, Mat2.det, katzParam, hMinf, es, eadd, emul, eneg, e0, e1]
    linear_combination (-1 : K.Carrier) * hi
  · intro K χ₁ χ₂ h1 h2
    have hi1 : χ₁ * K.inv χ₁ = 1 := K.mul_inv_cancel χ₁ h1
    have hi2 : χ₂ * K.inv χ₂ = 1 := K.mul_inv_cancel χ₂ h2
    rw [part3]
    simp only [katzParam, es, eadd, e1]
    constructor
    · intro h
      have hc : (χ₁ - χ₂) * (χ₁ * χ₂ - 1) = 0 := by
        linear_combination (χ₁ * χ₂) * h - χ₂ * hi1 + χ₁ * hi2
      rcases nzd K hc with h' | h'
      · left; linear_combination h'
      · right; linear_combination (-χ₁) * hi2 + K.inv χ₂ * h'
    · rintro (h | h)
      · rw [h]
      · linear_combination (1 - χ₂ * K.inv χ₁) * h - K.inv χ₁ * hi2 + χ₂ * hi1
  · intro K X Y
    constructor
    · simp only [DualMat2.mul, congK1Embed, DualMat2.mk.injEq]
      constructor
      · apply mat_ext <;> simp only [Mat2.mul, Mat2.id, eadd, emul, e0, e1] <;> ring
      · apply mat_ext <;> simp only [Mat2.mul, Mat2.add, Mat2.id, eadd, emul, e0, e1] <;> ring
    · simp only [DualMat2.mul, DualMat2.id, congK1Embed, DualMat2.mk.injEq]
      constructor
      · apply mat_ext <;> simp only [Mat2.mul, Mat2.id, eadd, emul, e0, e1] <;> ring
      · apply mat_ext <;> simp only [Mat2.mul, Mat2.add, Mat2.neg, Mat2.id, Mat2.zero,
          eadd, emul, eneg, e0, e1] <;> ring
  · rintro K ⟨lam, mu, hl, hm, hne⟩ G F fourier res hf hr
    exact ⟨fourier (hypergeomLS K lam), fourier (hypergeomLS K mu),
      fun h => hne ((part3 K lam mu).mp (hf _ _ h)), hr _ _ (part2 K lam mu hl hm)⟩
  · have n2 : katzParam F7 ⟨2, by decide⟩ ≠ F7.zero := fun h =>
      absurd (congrArg Fin.val h) (by decide)
    have n3 : katzParam F7 ⟨3, by decide⟩ ≠ F7.zero := fun h =>
      absurd (congrArg Fin.val h) (by decide)
    have n23 : katzParam F7 ⟨2, by decide⟩ ≠ katzParam F7 ⟨3, by decide⟩ := fun h =>
      absurd (congrArg Fin.val h) (by decide)
    exact ⟨(part1 F7 _ n2).2.2.2.2.2, (part1 F7 _ n3).2.2.2.2.2, part2 F7 _ _ n2 n3,
      fun h => n23 ((part3 F7 _ _).mp h)⟩
