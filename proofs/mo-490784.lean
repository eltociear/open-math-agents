import OMAStatements.S_mo_490784
import Mathlib

namespace OMA.P_mo_490784

variable {F : Type} [Group F] (φ : F →* F)

/-- Iterates of `φ` as monoid homomorphisms. -/
def itr : ℕ → (F →* F)
  | 0 => MonoidHom.id F
  | n + 1 => φ.comp (itr n)

lemma itr_apply (n : ℕ) (x : F) : itr φ n x = (⇑φ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- Transition maps of the directed system: iterates of `φ`. -/
def tr (i j : ℕ) (_ : i ≤ j) : F →* F := itr φ (j - i)

lemma tr_apply (i j : ℕ) (h : i ≤ j) (x : F) : tr φ i j h x = (⇑φ)^[j - i] x :=
  itr_apply φ (j - i) x

instance ds : DirectedSystem (fun _ : ℕ => F) (tr φ · · ·) where
  map_self i x := by
    show tr φ i i le_rfl x = x
    simp [tr_apply]
  map_map k j i hij hjk x := by
    show tr φ j k hjk (tr φ i j hij x) = tr φ i k (hij.trans hjk) x
    simp only [tr_apply]
    rw [← Function.iterate_add_apply]
    congr 1
    omega

/-- The direct limit group. -/
abbrev Lim : Type := DirectLimit (fun _ : ℕ => F) (tr φ)

/-- Canonical maps into the limit. -/
def inc (n : ℕ) : F →* Lim φ where
  toFun x := (⟦⟨n, x⟩⟧ : Lim φ)
  map_one' := (DirectLimit.one_def n).symm
  map_mul' x y := by
    have := DirectLimit.mul_def (f := tr φ) n x y
    exact this.symm

lemma inc_succ (n : ℕ) (x : F) : inc φ (n + 1) (φ x) = inc φ n x := by
  have h := DirectLimit.eq_of_le (f := tr φ) (⟨n, x⟩ : Σ _ : ℕ, F) (n + 1) (Nat.le_succ n)
  have e : tr φ n (n + 1) (Nat.le_succ n) x = φ x := by simp [tr_apply]
  show (⟦⟨n + 1, φ x⟩⟧ : Lim φ) = ⟦⟨n, x⟩⟧
  rw [h]
  show (⟦⟨n + 1, φ x⟩⟧ : Lim φ) = ⟦⟨n + 1, tr φ n (n + 1) (Nat.le_succ n) x⟩⟧
  rw [e]

lemma inc_surj (g : Lim φ) : ∃ (n : ℕ) (x : F), inc φ n x = g := by
  obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk (tr φ) g
  exact ⟨n, x, rfl⟩

lemma inc_inj (hφ : Function.Injective φ) (n : ℕ) : Function.Injective (inc φ n) := by
  have := DirectLimit.mk_injective (tr φ) (fun i j hij => by
    have : (⇑(tr φ i j hij)) = (⇑φ)^[j - i] := funext (tr_apply φ i j hij)
    rw [this]; exact hφ.iterate _) n
  exact this

end OMA.P_mo_490784

open OMA.P_mo_490784 in
/-- Take the direct limit of F along iterates of φ; injectivity passes to the inclusions, and every element is the image of some φ x, a product of commutators. -/
theorem OMA.solution : type_of% @OMA.S_mo_490784.main := by
  intro F _ φ hφ hc
  refine ⟨Lim φ, inferInstance, inc φ, inc_succ φ, inc_surj φ, inc_inj φ hφ, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    obtain ⟨n, x, rfl⟩ := inc_surj φ g
    rw [← inc_succ φ n x]
    have h1 : inc φ (n + 1) (φ x) ∈ Subgroup.map (inc φ (n + 1)) (commutator F) :=
      Subgroup.mem_map_of_mem _ (hc x)
    have h2 : Subgroup.map (inc φ (n + 1)) (commutator F) ≤ commutator (Lim φ) := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact h2 h1
  · intro hF
    exact (inc_inj φ hφ 0).nontrivial
