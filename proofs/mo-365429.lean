import OMAStatements.S_mo_365429
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Finsupp.SMulWithZero

namespace OMA.P_mo_365429

open OMA.S_mo_365429

theorem free (I : Type) : IsWhitehead (I →₀ ℤ) := by
  intro E _ i p _ hp _
  choose e he using hp
  refine ⟨Finsupp.liftAddHom (fun j => zmultiplesHom E (e (Finsupp.single j 1))), ?_⟩
  refine Finsupp.addHom_ext fun j m => ?_
  simp [zmultiplesHom_apply, map_zsmul, he]

theorem lift (A : Type) [AddCommGroup A] (hA : IsWhitehead A) (n : ℕ) (hn : 0 < n)
    (f : A →+ ZMod n) : ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a := by
  have : NeZero n := ⟨hn.ne'⟩
  let φ : A × ℤ →+ ZMod n :=
    f.comp (AddMonoidHom.fst A ℤ) - (Int.castAddHom (ZMod n)).comp (AddMonoidHom.snd A ℤ)
  have hφ : ∀ x : A × ℤ, x ∈ φ.ker ↔ f x.1 = (x.2 : ZMod n) := by
    intro x
    simp [φ, sub_eq_zero]
  let i : ℤ →+ φ.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.inr A ℤ).comp (AddMonoidHom.mulLeft (n : ℤ))) φ.ker
      (fun k => by rw [hφ]; simp)
  let p : φ.ker →+ A := (AddMonoidHom.fst A ℤ).comp φ.ker.subtype
  have hinj : Function.Injective i := by
    intro k k' h
    have h2 := congrArg (fun x : φ.ker => (x : A × ℤ).2) h
    simp [i] at h2
    rcases h2 with h2 | h2
    · exact h2
    · omega
  have hsurj : Function.Surjective p := by
    intro a
    refine ⟨⟨(a, ((f a).val : ℤ)), ?_⟩, rfl⟩
    rw [hφ]
    simp
  have hrk : i.range = p.ker := by
    ext ⟨⟨a, m⟩, hx⟩
    rw [hφ] at hx
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨k, hk⟩
      have h2 := congrArg (fun x : φ.ker => (x : A × ℤ).1) hk
      simpa [i, p] using h2.symm
    · intro ha
      simp only [p, AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
        AddMonoidHom.coe_fst] at ha
      subst ha
      simp only [map_zero] at hx
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m n).1 hx.symm
      refine ⟨k, ?_⟩
      apply Subtype.ext
      simp [i, hk]
  obtain ⟨s, hs⟩ := hA φ.ker i p hinj hsurj hrk
  refine ⟨(AddMonoidHom.snd A ℤ).comp (φ.ker.subtype.comp s), fun a => ?_⟩
  have h1 : ((s a : φ.ker) : A × ℤ).1 = a := by
    have := congrArg (fun g => g a) hs
    simpa [p] using this
  have h2 := (hφ _).1 (s a).2
  rw [h1] at h2
  simp [h2]

theorem zmod (n : ℕ) (hn : 0 < n) : IsWhitehead (ZMod n) ↔ n = 1 := by
  constructor
  · intro hW
    obtain ⟨g, hg⟩ := lift (ZMod n) hW n hn (AddMonoidHom.id _)
    have h0 : g 1 = 0 := by
      have h3 : (n : ℤ) * g 1 = 0 := by
        rw [← smul_eq_mul, ← map_zsmul]
        simp
      rcases mul_eq_zero.1 h3 with h | h
      · omega
      · exact h
    have h4 := hg 1
    rw [h0] at h4
    simp only [Int.cast_zero, AddMonoidHom.id_apply] at h4
    have h5 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h4.symm
    rw [ZMod.natCast_eq_zero_iff] at h5
    exact Nat.dvd_one.1 h5
  · rintro rfl
    intro E _ i p _ _ _
    refine ⟨0, ?_⟩
    ext x
    exact Subsingleton.elim _ _

end OMA.P_mo_365429

/-- Free groups: lift basis elements; pullback extension of ℤ → ZMod n gives lifting; Hom(ZMod n, ℤ)=0 forces n=1. -/
theorem OMA.solution : type_of% @OMA.S_mo_365429.main :=
  ⟨OMA.P_mo_365429.free, OMA.P_mo_365429.lift, OMA.P_mo_365429.zmod⟩
