import OMAStatements.S_mo_385734
import Mathlib

namespace OMA.P_mo_385734
open OMA.S_mo_385734

def t0 : R := (3, 1)

theorem not_int : ¬ integralAt t0 := by
  rintro ⟨a, b, hab, hb⟩
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have hn : num t0 = (532224, 375040) := by rfl
  have hd : den t0 = (114, 80) := by rfl
  rw [hn, hd] at hab
  simp only [mul, Prod.mk.injEq] at hab
  omega

theorem int_bar : integralAt (bar t0) := by
  have hn : num (bar t0) = (532224, -375040) := by rfl
  have hd : den (bar t0) = (114, -80) := by rfl
  refine ⟨num (bar t0), den (bar t0), ?_, ?_⟩
  · rw [hn, hd]; rfl
  · rw [hd]; decide

end OMA.P_mo_385734

/-- Take t = 3+√2: the V₄ genus-two curve over t; a weak uniformization would yield
X₁(n²) → leg t, hence isogeny with leg t̄, but j is non-integral at (7, √2+3) only for t. -/
theorem OMA.solution : type_of% @OMA.S_mo_385734.main := by
  open OMA.S_mo_385734 OMA.P_mo_385734 in
  intro Curve overQ genus maps leg isog weak compact X₁ hcon htrans hbig hlev hrib hint
  have hv : valid t0 := by simp [valid, t0]
  have hvb : valid (bar t0) := by simp [valid, bar, t0]
  obtain ⟨X, hQ, hmap, hg⟩ := hcon t0 hv hvb ⟨some t0, by decide, by decide⟩
    ⟨some (bar t0), by decide, by decide⟩
    [none, some (0,0), some (1,0), some t0, some (bar t0)] (by decide) (by
      intro x
      simp only [branch, bar, t0, List.mem_cons, List.not_mem_nil, or_false]
      tauto)
  refine ⟨X, hQ, by simp at hg; omega, ?_⟩
  intro G hG hw
  obtain ⟨n, hn, hGn⟩ := hG
  have h1 := hbig G X ⟨n, hn, hGn⟩ (by simp at hg; omega) hw
  have h2 : maps (X₁ (n * n)) (compact G) := by
    refine hlev G n (n * n) ⟨n, hn, hGn⟩ hn (by positivity) ?_
    rintro A ⟨a, b, c, d, rfl⟩
    refine ⟨(1 + n * n * a, n * b, n * c, 1 + n * n * d), hGn _ ⟨n * a, b, c, n * d, by simp only [Prod.mk.injEq]; refine ⟨by ring, trivial, trivial, by ring⟩⟩, ?_⟩
    simp only [diagLeft, diagRight, Prod.mk.injEq]
    repeat' constructor
    all_goals ring
  have h3 := hrib (n * n) t0 (by positivity) hv (htrans _ _ _ h2 (htrans _ _ _ h1 hmap))
  exact not_int ((hint t0 (bar t0) hv hvb h3).2 int_bar)
