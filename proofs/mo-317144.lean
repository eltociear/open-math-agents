import OMAStatements.S_mo_317144
import Mathlib

namespace OMA.P_mo_317144
open OMA.S_mo_317144

section gen
variable {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]

theorem br_mem {ι κ : Type} (br : L →ₗ[K] L →ₗ[K] L) (A : ι → Submodule K L)
    (B : κ → Submodule K L) (W : Submodule K L)
    (h : ∀ i j, ∀ u ∈ A i, ∀ v ∈ B j, br u v ∈ W)
    {u v : L} (hu : u ∈ ⨆ i, A i) (hv : v ∈ ⨆ j, B j) : br u v ∈ W := by
  refine Submodule.iSup_induction A (motive := fun u => br u v ∈ W) hu ?_ ?_ ?_
  · intro i u hu'
    refine Submodule.iSup_induction B (motive := fun v => br u v ∈ W) hv ?_ ?_ ?_
    · intro j v hv'
      exact h i j u hu' v hv'
    · simp
    · intro v1 v2 h1 h2
      rw [map_add]
      exact W.add_mem h1 h2
  · simp
  · intro u1 u2 h1 h2
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem h1 h2

theorem lc_zero (br : L →ₗ[K] L →ₗ[K] L) : lowerCentral K L br 0 = ⊤ := rfl
theorem lc_succ (br : L →ₗ[K] L →ₗ[K] L) (n : ℕ) : lowerCentral K L br (n + 1) =
    Submodule.span K {z | ∃ u : L, ∃ v ∈ lowerCentral K L br n, z = br u v} := rfl
theorem ds_zero (br : L →ₗ[K] L →ₗ[K] L) : derivedSeries K L br 0 = ⊤ := rfl
theorem ds_succ (br : L →ₗ[K] L →ₗ[K] L) (n : ℕ) : derivedSeries K L br (n + 1) =
    Submodule.span K {z | ∃ u ∈ derivedSeries K L br n, ∃ v ∈ derivedSeries K L br n, z = br u v} :=
  rfl

theorem gen_le (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j))
    (a b : ℤ) (x y : L) (hx : x ∈ G a) (hy : y ∈ G b) :
    lieSubgen K L br x y ≤
      ⨆ p : ℕ, ⨆ q : ℕ, if 1 ≤ p + q then G ((p : ℤ) * a + (q : ℤ) * b) else ⊥ := by
  unfold lieSubgen
  apply sInf_le
  refine ⟨?_, ?_, ?_⟩
  · refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem 0 ?_)
    simpa using hx
  · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 1 ?_)
    simpa using hy
  · intro u hu v hv
    refine br_mem br _ _ _ ?_ hu hv
    intro p p' u hu v hv
    refine br_mem br _ _ _ ?_ hu hv
    intro q q' u hu v hv
    have hu' : u ∈ (if 1 ≤ p + q then G ((p : ℤ) * a + (q : ℤ) * b) else ⊥) := hu
    have hv' : v ∈ (if 1 ≤ p' + q' then G ((p' : ℤ) * a + (q' : ℤ) * b) else ⊥) := hv
    by_cases h1 : 1 ≤ p + q
    · by_cases h2 : 1 ≤ p' + q'
      · rw [if_pos h1] at hu'
        rw [if_pos h2] at hv'
        refine Submodule.mem_iSup_of_mem (p + p') (Submodule.mem_iSup_of_mem (q + q') ?_)
        rw [if_pos (by omega)]
        have h3 := hG _ _ u hu' v hv'
        have e : ((p + p' : ℕ) : ℤ) * a + ((q + q' : ℕ) : ℤ) * b =
            ((p : ℤ) * a + (q : ℤ) * b) + ((p' : ℤ) * a + (q' : ℤ) * b) := by
          push_cast; ring
        rw [e]
        exact h3
      · rw [if_neg h2] at hv'
        rw [(Submodule.mem_bot K).mp hv']
        simp
    · rw [if_neg h1] at hu'
      rw [(Submodule.mem_bot K).mp hu']
      simp

theorem lc_le (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j))
    (htop : (⨆ k : ℤ, G k) = ⊤) (hpos : ∀ k : ℤ, k ≤ 0 → G k = ⊥) (n : ℕ) :
    lowerCentral K L br n ≤ ⨆ k : {k : ℤ // (n : ℤ) + 1 ≤ k}, G k := by
  have h1 : (⨆ k : ℤ, G k) ≤ ⨆ k : {k : ℤ // (1 : ℤ) ≤ k}, G k := by
    apply iSup_le
    intro k
    by_cases hk : k ≤ 0
    · rw [hpos k hk]; exact bot_le
    · intro w hw
      exact Submodule.mem_iSup_of_mem (⟨k, by omega⟩ : {k : ℤ // (1 : ℤ) ≤ k}) hw
  induction n with
  | zero =>
    rw [lc_zero, ← htop]
    apply iSup_le
    intro k
    by_cases hk : k ≤ 0
    · rw [hpos k hk]; exact bot_le
    · intro w hw
      exact Submodule.mem_iSup_of_mem
        (⟨k, by push_cast; omega⟩ : {k : ℤ // ((0 : ℕ) : ℤ) + 1 ≤ k}) hw
  | succ n ih =>
    rw [lc_succ]
    apply Submodule.span_le.mpr
    rintro z ⟨u, v, hv, rfl⟩
    have hu : u ∈ ⨆ k : {k : ℤ // (1 : ℤ) ≤ k}, G k := h1 (htop ▸ Submodule.mem_top)
    refine br_mem br _ _ _ ?_ hu (ih hv)
    rintro ⟨i, hi⟩ ⟨j, hj⟩ u hu v hv
    exact Submodule.mem_iSup_of_mem
      (⟨i + j, by push_cast; omega⟩ : {k : ℤ // ((n + 1 : ℕ) : ℤ) + 1 ≤ k}) (hG i j u hu v hv)

theorem ds_le (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j))
    (htop : (⨆ k : ℤ, G k) = ⊤) (hneg : ∀ k : ℤ, k < 0 → G k = ⊥)
    (hab : ∀ u ∈ G 0, ∀ v ∈ G 0, br u v = 0) (n : ℕ) :
    derivedSeries K L br n ≤ ⨆ k : {k : ℤ // (n : ℤ) ≤ k}, G k := by
  induction n with
  | zero =>
    rw [ds_zero, ← htop]
    apply iSup_le
    intro k
    by_cases hk : k < 0
    · rw [hneg k hk]; exact bot_le
    · intro w hw
      exact Submodule.mem_iSup_of_mem
        (⟨k, by push_cast; omega⟩ : {k : ℤ // ((0 : ℕ) : ℤ) ≤ k}) hw
  | succ n ih =>
    rw [ds_succ]
    apply Submodule.span_le.mpr
    rintro z ⟨u, hu, v, hv, rfl⟩
    refine br_mem br _ _ _ ?_ (ih hu) (ih hv)
    rintro ⟨i, hi⟩ ⟨j, hj⟩ u hu v hv
    by_cases h0 : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [hab u hu v hv]
      exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem
        (⟨i + j, by push_cast; omega⟩ : {k : ℤ // ((n + 1 : ℕ) : ℤ) ≤ k}) (hG i j u hu v hv)

theorem part1 (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j)) :
    (∀ (a b : ℤ) (x y : L), x ∈ G a → y ∈ G b →
      lieSubgen K L br x y ≤
        ⨆ p : ℕ, ⨆ q : ℕ, if 1 ≤ p + q then G ((p : ℤ) * a + (q : ℤ) * b) else ⊥) ∧
    (∀ (M : ℕ), (⨆ k : ℤ, G k) = ⊤ → (∀ k : ℤ, k ≤ 0 ∨ (M : ℤ) < k → G k = ⊥) →
      lowerCentral K L br M = ⊥) ∧
    (∀ (M : ℕ), (⨆ k : ℤ, G k) = ⊤ → (∀ k : ℤ, k < 0 ∨ (M : ℤ) < k → G k = ⊥) →
      (∀ u ∈ G 0, ∀ v ∈ G 0, br u v = 0) →
      derivedSeries K L br (M + 1) = ⊥) := by
  refine ⟨fun a b x y hx hy => gen_le br G hG a b x y hx hy, ?_, ?_⟩
  · intro M htop hz
    rw [eq_bot_iff]
    refine le_trans (lc_le br G hG htop (fun k hk => hz k (Or.inl hk)) M) ?_
    apply iSup_le
    rintro ⟨k, hk⟩
    rw [hz k (Or.inr (by omega))]
  · intro M htop hz hab
    rw [eq_bot_iff]
    refine le_trans (ds_le br G hG htop (fun k hk => hz k (Or.inl hk)) hab (M + 1)) ?_
    apply iSup_le
    rintro ⟨k, hk⟩
    rw [hz k (Or.inr (by push_cast at hk; omega))]

end gen

theorem span_prop {n : ℕ} (s : Set (Fin n → ℚ)) (P : (Fin n → ℚ) → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : ℚ) a, P a → P (c • a))
    (hs : ∀ z ∈ s, P z) : ∀ w ∈ Submodule.span ℚ s, P w := fun _ hw =>
  Submodule.span_induction (p := fun w _ => P w) (fun x hx => hs x hx) h0
    (fun a b _ _ ha hb => hadd a b ha hb) (fun c a _ ha => hsmul c a ha) hw

theorem mem_of_smul {M : Type} [AddCommGroup M] [Module ℚ M] (I : Submodule ℚ M) {c : ℚ}
    (hc : c ≠ 0) {E : M} (h : c • E ∈ I) : E ∈ I := by
  have h1 := I.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1

/-! b2 -/
theorem b2_0 (u v : Fin 2 → ℚ) : b2Br u v 0 = 0 := rfl
theorem b2_1 (u v : Fin 2 → ℚ) : b2Br u v 1 = u 0 * v 1 - u 1 * v 0 := rfl

theorem b2J (u v w : Fin 2 → ℚ) : b2Br u u = 0 ∧
    b2Br u (b2Br v w) + b2Br v (b2Br w u) + b2Br w (b2Br u v) = 0 := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [b2_0, b2_1] <;> ring

theorem b2gen (e0 e1 : Fin 2 → ℚ) (h00 : e0 0 = 1) (h01 : e0 1 = 0) (h10 : e1 0 = 0)
    (h11 : e1 1 = 1) : lieSubgen ℚ (Fin 2 → ℚ) b2Br e0 e1 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  unfold lieSubgen
  rw [Submodule.mem_sInf]
  rintro S ⟨h0, h1, -⟩
  have hv : v = v 0 • e0 + v 1 • e1 := by
    funext i; fin_cases i <;> simp [h00, h01, h10, h11]
  rw [hv]
  exact S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1)

theorem b2der : derivedSeries ℚ (Fin 2 → ℚ) b2Br 2 = ⊥ := by
  have e1 : derivedSeries ℚ (Fin 2 → ℚ) b2Br 1 = Submodule.span ℚ
      {z | ∃ u ∈ derivedSeries ℚ (Fin 2 → ℚ) b2Br 0, ∃ v ∈ derivedSeries ℚ (Fin 2 → ℚ) b2Br 0,
        z = b2Br u v} := rfl
  have e2 : derivedSeries ℚ (Fin 2 → ℚ) b2Br 2 = Submodule.span ℚ
      {z | ∃ u ∈ derivedSeries ℚ (Fin 2 → ℚ) b2Br 1, ∃ v ∈ derivedSeries ℚ (Fin 2 → ℚ) b2Br 1,
        z = b2Br u v} := rfl
  have h1 : ∀ w ∈ derivedSeries ℚ (Fin 2 → ℚ) b2Br 1, w 0 = 0 := by
    rw [e1]
    apply span_prop
    · rfl
    · intro a b ha hb; simp [ha, hb]
    · intro c a ha; simp [ha]
    · rintro z ⟨u, -, v, -, rfl⟩; exact b2_0 u v
  rw [eq_bot_iff, e2]
  apply Submodule.span_le.mpr
  rintro z ⟨u, hu, v, hv, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  funext i; fin_cases i <;> simp [b2_0, b2_1, h1 u hu, h1 v hv]

theorem b2iter (e0 e1 : Fin 2 → ℚ) (h00 : e0 0 = 1) (h01 : e0 1 = 0) (h10 : e1 0 = 0)
    (h11 : e1 1 = 1) : ∀ n : ℕ, iterAd b2Br e0 n e1 ≠ 0 := by
  have key : ∀ n : ℕ, iterAd b2Br e0 n e1 = e1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show b2Br e0 (iterAd b2Br e0 n e1) = e1
      rw [ih]
      funext i; fin_cases i <;> simp [b2_0, b2_1, h00, h01, h10, h11]
  intro n h
  rw [key] at h
  have h2 := congrFun h 1
  rw [h11] at h2
  simp at h2

/-! heis -/
theorem he_0 (u v : Fin 3 → ℚ) : heisBr u v 0 = 0 := rfl
theorem he_1 (u v : Fin 3 → ℚ) : heisBr u v 1 = 0 := rfl
theorem he_2 (u v : Fin 3 → ℚ) : heisBr u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

theorem heJ (u v w : Fin 3 → ℚ) : heisBr u u = 0 ∧
    heisBr u (heisBr v w) + heisBr v (heisBr w u) + heisBr w (heisBr u v) = 0 := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [he_0, he_1, he_2] <;> ring

theorem hegen (e0 e1 : Fin 3 → ℚ) (h00 : e0 0 = 1) (h01 : e0 1 = 0) (h02 : e0 2 = 0)
    (h10 : e1 0 = 0) (h11 : e1 1 = 1) (h12 : e1 2 = 0) :
    lieSubgen ℚ (Fin 3 → ℚ) heisBr e0 e1 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  unfold lieSubgen
  rw [Submodule.mem_sInf]
  rintro S ⟨h0, h1, h2⟩
  have hv : v = v 0 • e0 + v 1 • e1 + v 2 • heisBr e0 e1 := by
    funext i; fin_cases i <;> simp [he_0, he_1, he_2, h00, h01, h02, h10, h11, h12]
  rw [hv]
  exact S.add_mem (S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1)) (S.smul_mem _ (h2 _ h0 _ h1))

theorem helc1 : lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 ≠ ⊥ := by
  intro h
  have hm : heisBr (Pi.single 0 1) (Pi.single 1 1) ∈ lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, lc_succ]
    exact Submodule.subset_span ⟨_, _, by rw [lc_zero]; exact Submodule.mem_top, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  have h2 := congrFun hm 2
  simp [he_2] at h2

theorem helc2 : lowerCentral ℚ (Fin 3 → ℚ) heisBr 2 = ⊥ := by
  have h1 : ∀ w ∈ lowerCentral ℚ (Fin 3 → ℚ) heisBr 1, w 0 = 0 ∧ w 1 = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, lc_succ]
    apply span_prop
    · exact ⟨rfl, rfl⟩
    · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; simp [ha, hb, ha', hb']
    · rintro c a ⟨ha, ha'⟩; simp [ha, ha']
    · rintro z ⟨u, v, -, rfl⟩; exact ⟨he_0 u v, he_1 u v⟩
  rw [eq_bot_iff, show (2 : ℕ) = 1 + 1 from rfl, lc_succ]
  apply Submodule.span_le.mpr
  rintro z ⟨u, v, hv, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  funext i; fin_cases i <;> simp [he_0, he_1, he_2, (h1 v hv).1, (h1 v hv).2]

/-! engel -/
theorem en_0 (u v : Fin 4 → ℚ) : engelBr u v 0 = 0 := rfl
theorem en_1 (u v : Fin 4 → ℚ) : engelBr u v 1 = 0 := rfl
theorem en_2 (u v : Fin 4 → ℚ) : engelBr u v 2 = u 0 * v 1 - u 1 * v 0 := rfl
theorem en_3 (u v : Fin 4 → ℚ) : engelBr u v 3 = u 0 * v 2 - u 2 * v 0 := rfl

theorem enJ (u v w : Fin 4 → ℚ) : engelBr u u = 0 ∧
    engelBr u (engelBr v w) + engelBr v (engelBr w u) + engelBr w (engelBr u v) = 0 := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [en_0, en_1, en_2, en_3] <;> ring

theorem engen (e0 e1 : Fin 4 → ℚ) (h00 : e0 0 = 1) (h01 : e0 1 = 0) (h02 : e0 2 = 0)
    (h03 : e0 3 = 0) (h10 : e1 0 = 0) (h11 : e1 1 = 1) (h12 : e1 2 = 0) (h13 : e1 3 = 0) :
    lieSubgen ℚ (Fin 4 → ℚ) engelBr e0 e1 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  unfold lieSubgen
  rw [Submodule.mem_sInf]
  rintro S ⟨h0, h1, h2⟩
  have hv : v = v 0 • e0 + v 1 • e1 + v 2 • engelBr e0 e1 +
      v 3 • engelBr e0 (engelBr e0 e1) := by
    funext i
    fin_cases i <;> simp [en_0, en_1, en_2, en_3, h00, h01, h02, h03, h10, h11, h12, h13]
  rw [hv]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1))
    (S.smul_mem _ (h2 _ h0 _ h1))) (S.smul_mem _ (h2 _ h0 _ (h2 _ h0 _ h1)))

theorem enlc2 : lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 ≠ ⊥ := by
  intro h
  have hm1 : engelBr (Pi.single 0 1) (Pi.single 1 1) ∈ lowerCentral ℚ (Fin 4 → ℚ) engelBr 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, lc_succ]
    exact Submodule.subset_span ⟨_, _, by rw [lc_zero]; exact Submodule.mem_top, rfl⟩
  have hm : engelBr (Pi.single 0 1) (engelBr (Pi.single 0 1) (Pi.single 1 1)) ∈
      lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, lc_succ]
    exact Submodule.subset_span ⟨_, _, hm1, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  have h2 := congrFun hm 3
  simp [en_2, en_3] at h2

theorem enlc3 : lowerCentral ℚ (Fin 4 → ℚ) engelBr 3 = ⊥ := by
  have h1 : ∀ w ∈ lowerCentral ℚ (Fin 4 → ℚ) engelBr 1, w 0 = 0 ∧ w 1 = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, lc_succ]
    apply span_prop
    · exact ⟨rfl, rfl⟩
    · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; simp [ha, hb, ha', hb']
    · rintro c a ⟨ha, ha'⟩; simp [ha, ha']
    · rintro z ⟨u, v, -, rfl⟩; exact ⟨en_0 u v, en_1 u v⟩
  have h2 : ∀ w ∈ lowerCentral ℚ (Fin 4 → ℚ) engelBr 2, w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, lc_succ]
    apply span_prop
    · exact ⟨rfl, rfl, rfl⟩
    · rintro a b ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩; simp [ha, hb, ha', hb', ha'', hb'']
    · rintro c a ⟨ha, ha', ha''⟩; simp [ha, ha', ha'']
    · rintro z ⟨u, v, hv, rfl⟩
      exact ⟨en_0 u v, en_1 u v, by rw [en_2, (h1 v hv).1, (h1 v hv).2]; ring⟩
  rw [eq_bot_iff, show (3 : ℕ) = 2 + 1 from rfl, lc_succ]
  apply Submodule.span_le.mpr
  rintro z ⟨u, v, hv, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  funext i
  fin_cases i <;> simp [en_0, en_1, en_2, en_3, (h2 v hv).1, (h2 v hv).2.1, (h2 v hv).2.2]

/-! sl2 -/
theorem sl_0 (u v : Fin 3 → ℚ) : sl2Br u v 0 = 2 * (u 2 * v 0 - u 0 * v 2) := rfl
theorem sl_1 (u v : Fin 3 → ℚ) : sl2Br u v 1 = -2 * (u 2 * v 1 - u 1 * v 2) := rfl
theorem sl_2 (u v : Fin 3 → ℚ) : sl2Br u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

theorem slJ (u v w : Fin 3 → ℚ) : sl2Br u u = 0 ∧
    sl2Br u (sl2Br v w) + sl2Br v (sl2Br w u) + sl2Br w (sl2Br u v) = 0 := by
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [sl_0, sl_1, sl_2] <;> ring

theorem slgen (e0 e1 : Fin 3 → ℚ) (h00 : e0 0 = 1) (h01 : e0 1 = 0) (h02 : e0 2 = 0)
    (h10 : e1 0 = 0) (h11 : e1 1 = 1) (h12 : e1 2 = 0) :
    lieSubgen ℚ (Fin 3 → ℚ) sl2Br e0 e1 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  unfold lieSubgen
  rw [Submodule.mem_sInf]
  rintro S ⟨h0, h1, h2⟩
  have hv : v = v 0 • e0 + v 1 • e1 + v 2 • sl2Br e0 e1 := by
    funext i; fin_cases i <;> simp [sl_0, sl_1, sl_2, h00, h01, h02, h10, h11, h12]
  rw [hv]
  exact S.add_mem (S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1)) (S.smul_mem _ (h2 _ h0 _ h1))

theorem slder : ∀ n : ℕ, derivedSeries ℚ (Fin 3 → ℚ) sl2Br n = ⊤ := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ds_succ, ih, eq_top_iff]
    intro v _
    have hv : v = v 0 • sl2Br (Pi.single 2 (1 / 2)) (Pi.single 0 1) +
        v 1 • sl2Br (Pi.single 2 (-1 / 2)) (Pi.single 1 1) +
        v 2 • sl2Br (Pi.single 0 1) (Pi.single 1 1) := by
      funext i; fin_cases i <;> simp [sl_0, sl_1, sl_2] <;> ring
    rw [hv]
    have hm : ∀ a b : Fin 3 → ℚ, sl2Br a b ∈ Submodule.span ℚ
        {z | ∃ u ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ)), ∃ v ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ)),
          z = sl2Br u v} :=
      fun a b => Submodule.subset_span ⟨a, Submodule.mem_top, b, Submodule.mem_top, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hm _ _))
      (Submodule.smul_mem _ _ (hm _ _))) (Submodule.smul_mem _ _ (hm _ _))

theorem slsimple (I : Submodule ℚ (Fin 3 → ℚ))
    (hI : ∀ u : Fin 3 → ℚ, ∀ v ∈ I, sl2Br u v ∈ I) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff I).mp hbot
  have k2 : (Pi.single 2 1 : Fin 3 → ℚ) ∈ I → I = ⊤ := by
    intro h2
    have e0 : (-2 : ℚ) • (Pi.single 0 1 : Fin 3 → ℚ) = sl2Br (Pi.single 0 1) (Pi.single 2 1) := by
      funext i; fin_cases i <;> simp [sl_0, sl_1, sl_2]
    have e1 : (2 : ℚ) • (Pi.single 1 1 : Fin 3 → ℚ) = sl2Br (Pi.single 1 1) (Pi.single 2 1) := by
      funext i; fin_cases i <;> simp [sl_0, sl_1, sl_2]
    have m0 : (Pi.single 0 1 : Fin 3 → ℚ) ∈ I :=
      mem_of_smul I (by norm_num : (-2 : ℚ) ≠ 0) (e0 ▸ hI _ _ h2)
    have m1 : (Pi.single 1 1 : Fin 3 → ℚ) ∈ I :=
      mem_of_smul I (by norm_num : (2 : ℚ) ≠ 0) (e1 ▸ hI _ _ h2)
    rw [eq_top_iff]
    intro w _
    have hw : w = w 0 • (Pi.single 0 1 : Fin 3 → ℚ) + w 1 • (Pi.single 1 1 : Fin 3 → ℚ) +
        w 2 • (Pi.single 2 1 : Fin 3 → ℚ) := by
      funext i; fin_cases i <;> simp
    rw [hw]
    exact I.add_mem (I.add_mem (I.smul_mem _ m0) (I.smul_mem _ m1)) (I.smul_mem _ h2)
  have k0 : (Pi.single 0 1 : Fin 3 → ℚ) ∈ I → I = ⊤ := by
    intro h0
    have e : (-1 : ℚ) • (Pi.single 2 1 : Fin 3 → ℚ) = sl2Br (Pi.single 1 1) (Pi.single 0 1) := by
      funext i; fin_cases i <;> simp [sl_0, sl_1, sl_2]
    exact k2 (mem_of_smul I (by norm_num : (-1 : ℚ) ≠ 0) (e ▸ hI _ _ h0))
  have k1 : (Pi.single 1 1 : Fin 3 → ℚ) ∈ I → I = ⊤ := by
    intro h1
    have e : (1 : ℚ) • (Pi.single 2 1 : Fin 3 → ℚ) = sl2Br (Pi.single 0 1) (Pi.single 1 1) := by
      funext i; fin_cases i <;> simp [sl_0, sl_1, sl_2]
    exact k2 (mem_of_smul I (by norm_num : (1 : ℚ) ≠ 0) (e ▸ hI _ _ h1))
  by_cases h1 : v 1 = 0
  · by_cases h0 : v 0 = 0
    · have h2 : v 2 ≠ 0 := by
        intro h2
        apply hv0
        funext i; fin_cases i <;> simp [h0, h1, h2]
      have e : v 2 • (Pi.single 2 1 : Fin 3 → ℚ) = v := by
        funext i; fin_cases i <;> simp [h0, h1]
      have hm : v 2 • (Pi.single 2 1 : Fin 3 → ℚ) ∈ I := by rw [e]; exact hv
      exact k2 (mem_of_smul I h2 hm)
    · have e : (-2 * v 0) • (Pi.single 1 1 : Fin 3 → ℚ) =
          sl2Br (Pi.single 1 1) (sl2Br (Pi.single 1 1) v) := by
        funext i; fin_cases i <;> simp [sl_0, sl_1, sl_2]
      exact k1 (mem_of_smul I (by simpa using h0) (e ▸ hI _ _ (hI _ _ hv)))
  · have e : (-2 * v 1) • (Pi.single 0 1 : Fin 3 → ℚ) =
        sl2Br (Pi.single 0 1) (sl2Br (Pi.single 0 1) v) := by
      funext i; fin_cases i <;> simp [sl_0, sl_1, sl_2]
    exact k0 (mem_of_smul I (by simpa using h1) (e ▸ hI _ _ (hI _ _ hv)))

/-! gl3 -/
theorem gl_apply (A B : Fin 3 → Fin 3 → ℚ) (i j : Fin 3) : gl3Br A B i j =
    (A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j) -
    (B i 0 * A 0 j + B i 1 * A 1 j + B i 2 * A 2 j) := rfl

theorem glJ (A B C : Fin 3 → Fin 3 → ℚ) : gl3Br A A = 0 ∧
    gl3Br A (gl3Br B C) + gl3Br B (gl3Br C A) + gl3Br C (gl3Br A B) = 0 := by
  refine ⟨?_, ?_⟩ <;> funext i j <;> simp only [gl_apply, Pi.add_apply, Pi.zero_apply] <;> ring

def el (a b : Fin 3) : Fin 3 → Fin 3 → ℚ := fun i j => if i = a ∧ j = b then 1 else 0

theorem E_eq : sl3E = el 0 1 + el 1 2 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [sl3E, el]

theorem F_eq : sl3F = el 1 0 + (2 : ℚ) • el 2 1 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [sl3F, el]

theorem glgen (A : Fin 3 → Fin 3 → ℚ) (htr : A 0 0 + A 1 1 + A 2 2 = 0) :
    A ∈ lieSubgen ℚ (Fin 3 → Fin 3 → ℚ) gl3Br sl3E sl3F := by
  unfold lieSubgen
  rw [Submodule.mem_sInf]
  rintro S ⟨hE, hF, hbr⟩
  have hH := hbr _ hE _ hF
  have x12 : (3 : ℚ) • el 1 2 = gl3Br (gl3Br sl3E sl3F) sl3E := by
    rw [E_eq, F_eq]
    funext i j; fin_cases i <;> fin_cases j <;> simp [gl_apply, el] <;> norm_num
  have y21 : (-6 : ℚ) • el 2 1 = gl3Br (gl3Br sl3E sl3F) sl3F := by
    rw [E_eq, F_eq]
    funext i j; fin_cases i <;> fin_cases j <;> simp [gl_apply, el] <;> norm_num
  have m12 : el 1 2 ∈ S := mem_of_smul S (by norm_num : (3 : ℚ) ≠ 0) (x12 ▸ hbr _ hH _ hE)
  have m21 : el 2 1 ∈ S := mem_of_smul S (by norm_num : (-6 : ℚ) ≠ 0) (y21 ▸ hbr _ hH _ hF)
  have m01 : el 0 1 ∈ S := by
    have : el 0 1 = sl3E - el 1 2 := by rw [E_eq]; abel
    rw [this]; exact S.sub_mem hE m12
  have m10 : el 1 0 ∈ S := by
    have : el 1 0 = sl3F - (2 : ℚ) • el 2 1 := by rw [F_eq]; abel
    rw [this]; exact S.sub_mem hF (S.smul_mem _ m21)
  have hA : A = A 0 1 • el 0 1 + A 1 2 • el 1 2 + A 0 2 • gl3Br (el 0 1) (el 1 2) +
      A 1 0 • el 1 0 + A 2 1 • el 2 1 + A 2 0 • gl3Br (el 2 1) (el 1 0) +
      A 0 0 • gl3Br (el 0 1) (el 1 0) + (A 0 0 + A 1 1) • gl3Br (el 1 2) (el 2 1) := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [gl_apply, el] <;> linarith
  rw [hA]
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (S.smul_mem _ m01) (S.smul_mem _ m12)) (S.smul_mem _ (hbr _ m01 _ m12)))
    (S.smul_mem _ m10)) (S.smul_mem _ m21)) (S.smul_mem _ (hbr _ m21 _ m10)))
    (S.smul_mem _ (hbr _ m01 _ m10))) (S.smul_mem _ (hbr _ m12 _ m21))

end OMA.P_mo_317144

open OMA.S_mo_317144 OMA.P_mo_317144 in
/-- Degree bookkeeping through bilinearity of the bracket over suprema of graded pieces gives the general part; the concrete algebras are handled by explicit coordinate computations (basis vectors as iterated brackets, coordinate-vanishing invariants for the central/derived series, and the standard sl2 ideal argument). -/
theorem OMA.solution : type_of% @OMA.S_mo_317144.main :=
  ⟨fun br G hG => part1 br G hG,
   ⟨b2J, b2gen _ _ rfl rfl rfl rfl, b2der, b2iter _ _ rfl rfl rfl rfl⟩,
   ⟨heJ, hegen _ _ rfl rfl rfl rfl rfl rfl, helc1, helc2⟩,
   ⟨enJ, engen _ _ rfl rfl rfl rfl rfl rfl rfl rfl, enlc2, enlc3⟩,
   ⟨slJ, slgen _ _ rfl rfl rfl rfl rfl rfl, slder, slsimple⟩,
   ⟨glJ, glgen⟩⟩
