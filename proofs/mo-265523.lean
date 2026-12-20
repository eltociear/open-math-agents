import OMAStatements.S_mo_265523
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.P_mo_265523
open OMA.S_mo_265523

section general
variable {R E : Type} [CommRing R] [Ring E] [Algebra R E]

lemma d_one (D : S1DGA R E) : D.d 1 = 0 := by
  have h := D.d_leibniz 1 1
  simp only [mul_one, one_mul, D.ε_one] at h
  have : D.d 1 + D.d 1 = D.d 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

lemma ι_one (D : S1DGA R E) : D.ι 1 = 0 := by
  have h := D.ι_leibniz 1 1
  simp only [mul_one, one_mul, D.ε_one] at h
  have : D.ι 1 + D.ι 1 = D.ι 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

lemma d_ε (D : S1DGA R E) (x : E) : D.d (D.ε x) = - D.ε (D.d x) := by
  rw [D.ε_d, neg_neg]

lemma L_apply (D : S1DGA R E) (x : E) : lieDeriv D x = D.d (D.ι x) + D.ι (D.d x) := rfl

lemma L_mul (D : S1DGA R E) (x y : E) :
    lieDeriv D (x * y) = lieDeriv D x * y + x * lieDeriv D y := by
  simp only [L_apply, D.d_leibniz, D.ι_leibniz, map_add, D.ε_ι, d_ε, D.ε_invol, add_mul,
    mul_add, neg_mul]
  abel

lemma ε_Ω (D : S1DGA R E) (C : S1Connection D) : D.ε (D.d C.θ) = D.d C.θ := by
  rw [D.ε_d, C.ε_θ, map_neg, neg_neg]

lemma pow_facts (D : S1DGA R E) (C : S1Connection D) (k : ℕ) :
    D.d ((D.d C.θ) ^ k) = 0 ∧ D.ι ((D.d C.θ) ^ k) = 0 ∧ D.ε ((D.d C.θ) ^ k) = (D.d C.θ) ^ k := by
  induction k with
  | zero => exact ⟨by rw [pow_zero, d_one], by rw [pow_zero, ι_one], by rw [pow_zero, D.ε_one]⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [D.d_leibniz, h1, h3, D.d_sq, zero_mul, mul_zero, add_zero]
    · rw [D.ι_leibniz, h2, h3, C.ι_curv, zero_mul, mul_zero, add_zero]
    · rw [D.ε_mul, h3, ε_Ω]

lemma L_pow (D : S1DGA R E) (C : S1Connection D) (k : ℕ) : lieDeriv D ((D.d C.θ) ^ k) = 0 := by
  rw [L_apply, (pow_facts D C k).1, (pow_facts D C k).2.1, map_zero, map_zero, add_zero]

lemma L_θ (D : S1DGA R E) (C : S1Connection D) : lieDeriv D C.θ = 0 := by
  rw [L_apply, C.ι_θ, C.ι_curv, d_one, add_zero]

lemma L_ι (D : S1DGA R E) (x : E) (hx : lieDeriv D x = 0) : lieDeriv D (D.ι x) = 0 := by
  rw [L_apply, D.ι_sq, map_zero, zero_add]
  rw [L_apply] at hx
  have : D.d (D.ι x) = - D.ι (D.d x) := eq_neg_of_add_eq_zero_left hx
  rw [this, map_neg, D.ι_sq, neg_zero]

lemma ι_term (D : S1DGA R E) (C : S1Connection D) (k : ℕ) (x : E) :
    D.ι ((D.d C.θ) ^ k * x - (D.d C.θ) ^ k * C.θ * D.ι x) = 0 := by
  have h2 := (pow_facts D C k).2.1
  have h3 := (pow_facts D C k).2.2
  simp only [map_sub, D.ι_leibniz, h2, h3, C.ι_θ, D.ι_sq, zero_mul, mul_zero, zero_add,
    add_zero, mul_one, sub_self]

lemma L_term (D : S1DGA R E) (C : S1Connection D) (k : ℕ) (x : E) (hx : lieDeriv D x = 0) :
    lieDeriv D ((D.d C.θ) ^ k * x - (D.d C.θ) ^ k * C.θ * D.ι x) = 0 := by
  rw [map_sub, L_mul, L_mul, L_mul, L_pow, L_θ, L_ι D x hx, hx]
  simp

lemma d_term (D : S1DGA R E) (C : S1Connection D) (k : ℕ) (x : E) :
    D.d ((D.d C.θ) ^ k * x - (D.d C.θ) ^ k * C.θ * D.ι x) =
      ((D.d C.θ) ^ k * D.d x + (D.d C.θ) ^ k * C.θ * D.d (D.ι x)) -
        (D.d C.θ) ^ k * D.d C.θ * D.ι x := by
  have h1 := (pow_facts D C k).1
  have h3 := (pow_facts D C k).2.2
  simp only [map_sub, D.d_leibniz, h1, h3, D.ε_mul, C.ε_θ, zero_mul, zero_add, mul_neg, neg_mul]
  abel

variable (D : S1DGA R E) (C : S1Connection D) (N : ℕ)

lemma cd_zero (f : Fin (N + 1) → E) (k : Fin (N + 1)) (hk : k.val = 0) :
    cartanDiff D N f k = D.d (f k) := by
  simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dif_pos hk]

lemma cd_succ (f : Fin (N + 1) → E) (k : Fin (N + 1)) (hk : k.val ≠ 0) :
    cartanDiff D N f k = D.d (f k) - D.ι (f ⟨k.val - 1, by omega⟩) := by
  simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dif_neg hk]

lemma cw_apply (f : Fin (N + 1) → E) : chernWeilMap D C N f =
    ∑ k : Fin (N + 1), ((D.d C.θ) ^ k.val * f k - (D.d C.θ) ^ k.val * C.θ * D.ι (f k)) := rfl

lemma cd_sq (f : Fin (N + 1) → E) (hL : ∀ k, lieDeriv D (f k) = 0) :
    cartanDiff D N (cartanDiff D N f) = 0 := by
  funext k
  rw [Pi.zero_apply]
  by_cases hk : k.val = 0
  · rw [cd_zero D N _ k hk, cd_zero D N _ k hk, D.d_sq]
  · rw [cd_succ D N _ k hk, cd_succ D N _ k hk, map_sub, D.d_sq, zero_sub]
    have hL' := hL ⟨k.val - 1, by omega⟩
    rw [L_apply] at hL'
    by_cases hk1 : k.val - 1 = 0
    · rw [cd_zero D N _ ⟨k.val - 1, by omega⟩ hk1, ← neg_add', hL', neg_zero]
    · rw [cd_succ D N _ ⟨k.val - 1, by omega⟩ hk1, map_sub, D.ι_sq, sub_zero, ← neg_add', hL',
        neg_zero]

lemma cw_basic (f : Fin (N + 1) → E) (hL : ∀ k, lieDeriv D (f k) = 0) :
    chernWeilMap D C N f ∈ basicSubmodule D := by
  refine Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
  · rw [cw_apply, map_sum]
    exact Finset.sum_eq_zero (fun k _ => ι_term D C _ _)
  · rw [cw_apply, map_sum]
    exact Finset.sum_eq_zero (fun k _ => L_term D C _ _ (hL k))

lemma cw_comm (f : Fin (N + 1) → E) (hL : ∀ k, lieDeriv D (f k) = 0)
    (hN : (D.d C.θ) ^ (N + 1) = 0) :
    D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f) := by
  let T : Fin (N + 1) → E := fun k => (D.d C.θ) ^ k.val * D.d (f k) + (D.d C.θ) ^ k.val * C.θ * D.d (D.ι (f k))
  let a : Fin (N + 1) → E := fun k =>
    if h : k.val = 0 then 0 else (D.d C.θ) ^ k.val * D.ι (f ⟨k.val - 1, by omega⟩)
  have e1 : D.d (chernWeilMap D C N f) = ∑ k, (T k - (D.d C.θ) ^ k.val * (D.d C.θ) * D.ι (f k)) := by
    rw [cw_apply, map_sum]
    exact Finset.sum_congr rfl (fun k _ => d_term D C _ _)
  have e2 : chernWeilMap D C N (cartanDiff D N f) = ∑ k, (T k - a k) := by
    rw [cw_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hL' := hL k
    rw [L_apply] at hL'
    have hid : D.ι (D.d (f k)) = - D.d (D.ι (f k)) := eq_neg_of_add_eq_zero_right hL'
    by_cases hk : k.val = 0
    · simp only [T, a, hk, dif_pos, cd_zero D N _ k hk, hid]
      simp only [mul_neg, sub_neg_eq_add, sub_zero]
    · simp only [T, a, hk, dif_neg, not_false_eq_true, cd_succ D N _ k hk, map_sub, D.ι_sq,
        sub_zero, hid, mul_sub, mul_neg]
      abel
  rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : (D.d C.θ) ^ (Fin.last N).val * (D.d C.θ) * D.ι (f (Fin.last N)) = 0 := by
    rw [Fin.val_last, ← pow_succ, hN, zero_mul]
  rw [hlast, add_zero]
  rw [show a 0 = 0 from dif_pos rfl, zero_add]
  simp only [a, Fin.val_succ, Fin.coe_castSucc, Nat.add_one_ne_zero, dite_false, pow_succ,
    Nat.add_sub_cancel]
  rfl

theorem exists_HΦ (A : Submodule R E) (hA : A ≤ invSubmodule D)
    (_hcl : ∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) (hN : (D.d C.θ) ^ (N + 1) = 0) :
    ∃ HΦ : CartanCohomology D N A →ₗ[R] BasicCohomology D,
      ∀ (f : Fin (N + 1) → E)
        (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
        (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
        HΦ (Submodule.Quotient.mk ⟨f, hf⟩) = Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩ := by
  let subA : Submodule R (Fin (N + 1) → E) := Submodule.pi Set.univ (fun _ => A)
  let Z : Submodule R (Fin (N + 1) → E) := subA ⊓ LinearMap.ker (cartanDiff D N)
  let Zb : Submodule R E := basicSubmodule D ⊓ LinearMap.ker D.d
  have hLA : ∀ g ∈ subA, ∀ k, lieDeriv D (g k) = 0 := fun g hg k =>
    LinearMap.mem_ker.mp (hA ((Submodule.mem_pi).mp hg k (Set.mem_univ _)))
  have hmem : ∀ z : Z, chernWeilMap D C N z.1 ∈ Zb := by
    intro z
    have hz := Submodule.mem_inf.mp z.2
    refine Submodule.mem_inf.mpr ⟨cw_basic D C N _ (hLA _ hz.1), LinearMap.mem_ker.mpr ?_⟩
    rw [cw_comm D C N _ (hLA _ hz.1) hN, LinearMap.mem_ker.mp hz.2, map_zero]
  let φ : Z →ₗ[R] Zb := ((chernWeilMap D C N).comp Z.subtype).codRestrict Zb hmem
  refine ⟨Submodule.mapQ _ _ φ ?_, fun f hf hΦ => rfl⟩
  intro z hz
  rw [Submodule.mem_comap, LinearMap.mem_range] at hz
  obtain ⟨g, hg⟩ := hz
  rw [Submodule.mem_comap, Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨⟨chernWeilMap D C N g.1, cw_basic D C N _ (hLA _ g.2)⟩, ?_⟩
  rw [LinearMap.domRestrict_apply] at hg ⊢
  change D.d (chernWeilMap D C N g.1) = chernWeilMap D C N z.1
  rw [cw_comm D C N _ (hLA _ g.2) hN, hg]
  rfl

end general

section concrete
open TrivSqZeroExt
variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

def ιL : TrivSqZeroExt B B →ₗ[K] TrivSqZeroExt B B where
  toFun x := inl x.snd
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def εL : TrivSqZeroExt B B →ₗ[K] TrivSqZeroExt B B where
  toFun x := inl x.fst - inr x.snd
  map_add' x y := by ext <;> simp <;> abel
  map_smul' c x := by ext <;> simp [smul_sub]

def D0 : S1DGA K (TrivSqZeroExt B B) where
  d := 0
  ι := ιL
  ε := εL
  d_sq _ := rfl
  ι_sq x := by ext <;> simp [ιL]
  ε_invol x := by ext <;> simp [εL]
  ε_mul x y := by
    ext <;> simp [εL, fst_mul, snd_mul, MulOpposite.smul_eq_mul_unop] <;> ring
  ε_one := by ext <;> simp [εL]
  ε_d _ := by simp
  ε_ι x := by ext <;> simp [εL, ιL]
  d_leibniz _ _ := by simp
  ι_leibniz x y := by
    ext <;> simp [εL, ιL, fst_mul, snd_mul, MulOpposite.smul_eq_mul_unop] <;> ring

def C0 : S1Connection (D0 (K := K) (B := B)) where
  θ := inr 1
  ε_θ := by ext <;> simp [D0, εL]
  ι_θ := by ext <;> simp [D0, ιL]
  ι_curv := by simp [D0]

@[simp] lemma D0_d : (D0 (K := K) (B := B)).d = 0 := rfl
@[simp] lemma D0_ι : (D0 (K := K) (B := B)).ι = ιL := rfl

def A0 : Submodule K (TrivSqZeroExt B B) := LinearMap.range (Algebra.linearMap K (TrivSqZeroExt B B))

lemma ι_A0 (a : TrivSqZeroExt B B) (ha : a ∈ (A0 (K := K))) : (ιL (K := K)) a = 0 := by
  obtain ⟨c, rfl⟩ := ha
  ext <;> simp [ιL] <;> first | rfl | simp [TrivSqZeroExt.algebraMap_eq_inl']

lemma one_mem_A0 : (1 : TrivSqZeroExt B B) ∈ (A0 (K := K)) := ⟨1, by simp⟩

lemma hA0 : (A0 (K := K) (B := B)) ≤ invSubmodule (D0 (K := K) (B := B)) := by
  intro a _
  show lieDeriv (D0 (K := K) (B := B)) a = 0
  simp [L_apply]

lemma hcl0 : ∀ a ∈ (A0 (K := K) (B := B)), (D0 (K := K)).d a ∈ (A0 (K := K) (B := B)) ∧ (D0 (K := K)).ι a ∈ (A0 (K := K) (B := B)) := by
  intro a ha
  simp only [D0_d, LinearMap.zero_apply, D0_ι, ι_A0 (K := K) a ha, and_self, Submodule.zero_mem]

lemma hN0 : ((D0 (K := K) (B := B)).d (C0 (K := K)).θ) ^ (2 + 1) = 0 := by simp

lemma cw0 (f : Fin 3 → TrivSqZeroExt B B) (hf : ∀ k, f k ∈ (A0 (K := K))) :
    chernWeilMap (D0 (K := K)) (C0 (K := K) (B := B)) 2 f = f 0 := by
  rw [cw_apply]
  simp [Fin.sum_univ_three, ι_A0 (K := K) _ (hf _)]

lemma nontriv1 [Nontrivial B] : (1 : TrivSqZeroExt B B) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.fst h
  simp at this

theorem not_inj [Nontrivial B] (HΦ : CartanCohomology (D0 (K := K) (B := B)) 2 (A0 (K := K) (B := B)) →ₗ[K]
      BasicCohomology (D0 (K := K) (B := B)))
    (hH : ∀ (f : Fin (2 + 1) → TrivSqZeroExt B B)
        (hf : f ∈ Submodule.pi Set.univ (fun _ => (A0 (K := K) (B := B))) ⊓ LinearMap.ker (cartanDiff (D0 (K := K) (B := B)) 2))
        (hΦ : chernWeilMap (D0 (K := K) (B := B)) (C0 (K := K) (B := B)) 2 f ∈ basicSubmodule (D0 (K := K) (B := B)) ⊓ LinearMap.ker (D0 (K := K)).d),
        HΦ (Submodule.Quotient.mk ⟨f, hf⟩) = Submodule.Quotient.mk ⟨chernWeilMap (D0 (K := K) (B := B)) (C0 (K := K) (B := B)) 2 f, hΦ⟩) :
    ¬ Function.Injective HΦ := by
  intro hinj
  let f0 : Fin 3 → TrivSqZeroExt B B := fun k => if k = 1 then 1 else 0
  have hf0A : ∀ k, f0 k ∈ (A0 (K := K)) := by
    intro k; simp only [f0]; split_ifs
    · exact one_mem_A0
    · exact Submodule.zero_mem _
  have hcd : ∀ g : Fin 3 → TrivSqZeroExt B B, (∀ k, g k ∈ (A0 (K := K))) →
      cartanDiff (D0 (K := K)) 2 g = 0 := by
    intro g hg
    funext k
    by_cases hk : k.val = 0
    · rw [cd_zero _ _ _ k hk]; simp
    · rw [cd_succ _ _ _ k hk]; simp [ι_A0 (K := K) _ (hg _)]
  have hf0 : f0 ∈ Submodule.pi Set.univ (fun _ => (A0 (K := K) (B := B))) ⊓ LinearMap.ker (cartanDiff (D0 (K := K) (B := B)) 2) :=
    Submodule.mem_inf.mpr ⟨Submodule.mem_pi.mpr (fun k _ => hf0A k),
      LinearMap.mem_ker.mpr (hcd _ hf0A)⟩
  have hz : chernWeilMap (D0 (K := K)) (C0 (K := K) (B := B)) 2 f0 = 0 := by
    rw [cw0 _ hf0A]; simp [f0]
  have hΦ0 : chernWeilMap (D0 (K := K)) (C0 (K := K) (B := B)) 2 f0 ∈ basicSubmodule (D0 (K := K) (B := B)) ⊓ LinearMap.ker (D0 (K := K)).d := by
    rw [hz]; exact Submodule.zero_mem _
  have h1 := hH f0 hf0 hΦ0
  have h2 : HΦ (Submodule.Quotient.mk ⟨f0, hf0⟩) = HΦ 0 := by
    rw [h1, map_zero]
    have : (⟨chernWeilMap (D0 (K := K) (B := B)) (C0 (K := K) (B := B)) 2 f0, hΦ0⟩ : ↥(basicSubmodule (D0 (K := K) (B := B)) ⊓
        LinearMap.ker (D0 (K := K)).d)) = 0 := Subtype.ext hz
    rw [this, Submodule.Quotient.mk_zero]
  have h3 := hinj h2
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range] at h3
  obtain ⟨g, hg⟩ := h3
  rw [LinearMap.domRestrict_apply, hcd _ (fun k => Submodule.mem_pi.mp g.2 k (Set.mem_univ _))] at hg
  have := congrFun hg 1
  simp [f0] at this


theorem not_surj2 (HΦ : CartanCohomology (D0 (K := K) (B := K × K)) 2 (A0 (K := K)) →ₗ[K]
      BasicCohomology (D0 (K := K) (B := K × K)))
    (hH : ∀ (f : Fin (2 + 1) → TrivSqZeroExt (K × K) (K × K))
        (hf : f ∈ Submodule.pi Set.univ (fun _ => (A0 (K := K))) ⊓
          LinearMap.ker (cartanDiff (D0 (K := K)) 2))
        (hΦ : chernWeilMap (D0 (K := K)) C0 2 f ∈ basicSubmodule (D0 (K := K)) ⊓
          LinearMap.ker (D0 (K := K) (B := K × K)).d),
        HΦ (Submodule.Quotient.mk ⟨f, hf⟩) = Submodule.Quotient.mk ⟨chernWeilMap D0 C0 2 f, hΦ⟩) :
    ¬ Function.Surjective HΦ := by
  intro hs
  let x0 : TrivSqZeroExt (K × K) (K × K) := inl (1, 0)
  have hx0 : x0 ∈ basicSubmodule (D0 (K := K)) ⊓ LinearMap.ker (D0 (K := K) (B := K × K)).d := by
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ?_,
      LinearMap.mem_ker.mpr ?_⟩, LinearMap.mem_ker.mpr (by simp)⟩
    · ext <;> simp [ιL, x0]
    · show lieDeriv D0 x0 = 0
      simp [L_apply]
  obtain ⟨c, hc⟩ := hs (Submodule.Quotient.mk ⟨x0, hx0⟩)
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hfA : ∀ k, f k ∈ (A0 (K := K)) := fun k =>
    Submodule.mem_pi.mp (Submodule.mem_inf.mp hf).1 k (Set.mem_univ _)
  have hΦ : chernWeilMap (D0 (K := K)) C0 2 f ∈ basicSubmodule (D0 (K := K)) ⊓
      LinearMap.ker (D0 (K := K) (B := K × K)).d := by
    rw [cw0 _ hfA]
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ?_,
      LinearMap.mem_ker.mpr ?_⟩, LinearMap.mem_ker.mpr (by simp)⟩
    · exact ι_A0 (K := K) _ (hfA 0)
    · show lieDeriv D0 (f 0) = 0
      simp [L_apply]
  rw [hH f hf hΦ, Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range] at hc
  obtain ⟨y, hy⟩ := hc
  rw [LinearMap.domRestrict_apply] at hy
  have hy2 : (0 : TrivSqZeroExt (K × K) (K × K)) = chernWeilMap (D0 (K := K)) C0 2 f - x0 := hy
  rw [cw0 _ hfA] at hy2
  have key : f 0 = x0 := (sub_eq_zero.mp hy2.symm)
  obtain ⟨c, hc0⟩ := hfA 0
  rw [← hc0] at key
  have h1 := congrArg (fun z => z.fst.1) key
  have h2 := congrArg (fun z => z.fst.2) key
  simp only [x0, algebraMap_eq_inl', fst_inl, Prod.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

lemma cd_A0 (g : Fin 3 → TrivSqZeroExt B B) (hg : ∀ k, g k ∈ (A0 (K := K))) :
    cartanDiff (D0 (K := K)) 2 g = 0 := by
  funext k
  by_cases hk : k.val = 0
  · rw [cd_zero _ _ _ k hk]; simp
  · rw [cd_succ _ _ _ k hk]; simp [ι_A0 (K := K) _ (hg _)]

theorem surj3 (HΦ : CartanCohomology (D0 (K := K) (B := K)) 2 (A0 (K := K)) →ₗ[K]
      BasicCohomology (D0 (K := K) (B := K)))
    (hH : ∀ (f : Fin (2 + 1) → TrivSqZeroExt K K)
        (hf : f ∈ Submodule.pi Set.univ (fun _ => (A0 (K := K))) ⊓
          LinearMap.ker (cartanDiff (D0 (K := K)) 2))
        (hΦ : chernWeilMap (D0 (K := K)) C0 2 f ∈ basicSubmodule (D0 (K := K)) ⊓
          LinearMap.ker (D0 (K := K) (B := K)).d),
        HΦ (Submodule.Quotient.mk ⟨f, hf⟩) = Submodule.Quotient.mk ⟨chernWeilMap D0 C0 2 f, hΦ⟩) :
    Function.Surjective HΦ := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hιx : (ιL (K := K)) x = 0 :=
    LinearMap.mem_ker.mp (Submodule.mem_inf.mp (Submodule.mem_inf.mp hx).1).1
  have hxA : x ∈ (A0 (K := K)) := by
    refine ⟨x.fst, ?_⟩
    have := congrArg TrivSqZeroExt.fst hιx
    simp [ιL] at this
    ext
    · simp [algebraMap_eq_inl']
    · simp [algebraMap_eq_inl', this]
  let f : Fin 3 → TrivSqZeroExt K K := fun k => if k = 0 then x else 0
  have hfA : ∀ k, f k ∈ (A0 (K := K)) := by
    intro k; simp only [f]; split_ifs
    · exact hxA
    · exact Submodule.zero_mem _
  have hf : f ∈ Submodule.pi Set.univ (fun _ => (A0 (K := K))) ⊓
      LinearMap.ker (cartanDiff (D0 (K := K)) 2) :=
    Submodule.mem_inf.mpr ⟨Submodule.mem_pi.mpr (fun k _ => hfA k),
      LinearMap.mem_ker.mpr (cd_A0 _ hfA)⟩
  have he : chernWeilMap (D0 (K := K)) C0 2 f = x := by rw [cw0 _ hfA]; simp [f]
  have hΦ : chernWeilMap (D0 (K := K)) C0 2 f ∈ basicSubmodule (D0 (K := K)) ⊓
      LinearMap.ker (D0 (K := K) (B := K)).d := by rw [he]; exact hx
  refine ⟨Submodule.Quotient.mk ⟨f, hf⟩, ?_⟩
  rw [hH f hf hΦ]
  congr 1
  exact Subtype.ext he

end concrete

end OMA.P_mo_265523

/-- Direct algebraic verification of the Chern-Weil identities, plus explicit dual-number models
`(K×K)[θ]` (non-surjective, non-injective) and `K[θ]` (surjective, non-injective) with `d = 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_265523.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R E _ _ _ D C N A hA hcl hN
    have hLA : ∀ f : Fin (N + 1) → E, (∀ k, f k ∈ A) → ∀ k, OMA.S_mo_265523.lieDeriv D (f k) = 0 :=
      fun f hf k => LinearMap.mem_ker.mp (hA (hf k))
    exact ⟨fun f hf => ⟨OMA.P_mo_265523.cd_sq D N f (hLA f hf), OMA.P_mo_265523.cw_basic D C N f (hLA f hf),
      OMA.P_mo_265523.cw_comm D C N f (hLA f hf) hN⟩, OMA.P_mo_265523.exists_HΦ D C N A hA hcl hN⟩
  · intro K _
    obtain ⟨HΦ, hH⟩ := OMA.P_mo_265523.exists_HΦ (OMA.P_mo_265523.D0 (K := K) (B := K × K)) OMA.P_mo_265523.C0 2 OMA.P_mo_265523.A0 OMA.P_mo_265523.hA0 OMA.P_mo_265523.hcl0 OMA.P_mo_265523.hN0
    exact ⟨_, _, _, OMA.P_mo_265523.D0, OMA.P_mo_265523.C0, OMA.P_mo_265523.A0, OMA.P_mo_265523.hA0, OMA.P_mo_265523.hcl0, OMA.P_mo_265523.hN0, HΦ, hH, OMA.P_mo_265523.not_surj2 HΦ hH, OMA.P_mo_265523.not_inj HΦ hH⟩
  · intro K _
    obtain ⟨HΦ, hH⟩ := OMA.P_mo_265523.exists_HΦ (OMA.P_mo_265523.D0 (K := K) (B := K)) OMA.P_mo_265523.C0 2 OMA.P_mo_265523.A0 OMA.P_mo_265523.hA0 OMA.P_mo_265523.hcl0 OMA.P_mo_265523.hN0
    exact ⟨_, _, _, OMA.P_mo_265523.D0, OMA.P_mo_265523.C0, OMA.P_mo_265523.A0, OMA.P_mo_265523.hA0, OMA.P_mo_265523.hcl0, OMA.P_mo_265523.hN0, HΦ, hH, OMA.P_mo_265523.surj3 HΦ hH, OMA.P_mo_265523.not_inj HΦ hH⟩
