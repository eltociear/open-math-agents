import OMAStatements.S_mo_303779
import Mathlib

namespace OMA.P_mo_303779

open OMA.S_mo_303779

instance instACG (V : QVec) : AddCommGroup V.Carrier :=
  { @AddGroup.ofLeftAxioms V.Carrier ⟨V.add⟩ ⟨V.neg⟩ ⟨V.zero⟩ V.add_assoc V.zero_add
      V.add_left_neg with
    add_comm := V.add_comm }

instance instMod (V : QVec) : Module ℚ V.Carrier :=
  @Module.ofMinimalAxioms ℚ V.Carrier _ _ ⟨V.smul⟩ V.smul_add V.add_smul V.mul_smul V.one_smul

lemma add_def (V : QVec) (a b : V.Carrier) : V.add a b = a + b := rfl
lemma neg_def (V : QVec) (a : V.Carrier) : V.neg a = -a := rfl
lemma zero_def (V : QVec) : V.zero = 0 := rfl
lemma smul_def (V : QVec) (r : ℚ) (a : V.Carrier) : V.smul r a = r • a := rfl
lemma qsub_def (V : QVec) (a b : V.Carrier) : qSub V a b = a - b :=
  (sub_eq_add_neg a b).symm

lemma hom_add {V W : QVec} (f : QHom V W) (a b : V.Carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b
lemma hom_smul {V W : QVec} (f : QHom V W) (r : ℚ) (a : V.Carrier) :
    f.toFun (r • a) = r • f.toFun a := f.map_smul r a
lemma hom_zero {V W : QVec} (f : QHom V W) : f.toFun 0 = 0 :=
  (AddMonoidHom.mk' f.toFun (hom_add f)).map_zero
lemma hom_neg {V W : QVec} (f : QHom V W) (a : V.Carrier) :
    f.toFun (-a) = -f.toFun a := (AddMonoidHom.mk' f.toFun (hom_add f)).map_neg a
lemma hom_sub {V W : QVec} (f : QHom V W) (a b : V.Carrier) :
    f.toFun (a - b) = f.toFun a - f.toFun b := (AddMonoidHom.mk' f.toFun (hom_add f)).map_sub a b

lemma oneSubT_def (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    oneSubT D n x = x - (D.t n).toFun x := qsub_def _ _ _

lemma b_sq' (D : GenCyclicData) (n : Nat) (x : (D.C (n + 1 + 1)).Carrier) :
    (D.b n).toFun ((D.b (n + 1)).toFun x) = 0 := D.b_sq n x
lemma b'_sq' (D : GenCyclicData) (n : Nat) (x : (D.C (n + 1 + 1)).Carrier) :
    (D.b' n).toFun ((D.b' (n + 1)).toFun x) = 0 := D.b'_sq n x
lemma osb (D : GenCyclicData) (n : Nat) (x : (D.C (n + 1)).Carrier) :
    (D.b' n).toFun x - (D.t n).toFun ((D.b' n).toFun x) =
      (D.b n).toFun (x - (D.t (n + 1)).toFun x) := D.one_sub_t_b' n x
lemma bn (D : GenCyclicData) (n : Nat) (x : (D.C (n + 1)).Carrier) :
    (D.b' n).toFun ((D.norm (n + 1)).toFun x) = (D.norm n).toFun ((D.b n).toFun x) :=
  D.b'_norm n x
lemma otn (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    (D.norm n).toFun x - (D.t n).toFun ((D.norm n).toFun x) = 0 := D.one_sub_t_norm n x
lemma nto (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    (D.norm n).toFun (x - (D.t n).toFun x) = 0 := D.norm_one_sub_t n x
lemma nlc (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    (D.norm n).toFun ((D.lamInv n).toFun x) = (D.lamInv n).toFun ((D.norm n).toFun x) :=
  D.norm_lamInv_comm n x
lemma ost (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    (D.lamInv n).toFun ((D.sigma n).toFun x) -
      (D.t n).toFun ((D.lamInv n).toFun ((D.sigma n).toFun x)) =
      x - (D.lamInv n).toFun ((D.norm n).toFun x) := D.one_sub_t_sigmaTilde n x
lemma sot (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    (D.lamInv n).toFun ((D.sigma n).toFun (x - (D.t n).toFun x)) =
      x - (D.lamInv n).toFun ((D.norm n).toFun x) := D.sigmaTilde_one_sub_t n x

lemma delta_even (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 1)) (p q : Nat)
    (h : p + q = n) (hp : p % 2 = 0) :
    deltaCC D n xi p q h = (D.b q).toFun (xi p (q + 1) (by omega)) +
      (xi (p + 1) q (by omega) - (D.t q).toFun (xi (p + 1) q (by omega))) := by
  unfold deltaCC
  simp only [hp]
  rfl

lemma delta_odd (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 1)) (p q : Nat)
    (h : p + q = n) (hp : p % 2 = 1) :
    deltaCC D n xi p q h = -(D.b' q).toFun (xi p (q + 1) (by omega)) +
      (D.norm q).toFun (xi (p + 1) q (by omega)) := by
  unfold deltaCC
  simp only [hp]
  rfl

lemma part1 (D : GenCyclicData) (n : Nat) :
    (∀ x y : TotCC D (n + 1),
        deltaCC D n (totCCAdd D (n + 1) x y) =
          totCCAdd D n (deltaCC D n x) (deltaCC D n y)) ∧
      (∀ (r : Rat) (x : TotCC D (n + 1)),
        deltaCC D n (totCCSmul D (n + 1) r x) =
          totCCSmul D n r (deltaCC D n x)) ∧
      (∀ x : TotCC D (n + 2),
        deltaCC D n (deltaCC D (n + 1) x) = totCCZero D n) ∧
      (∀ x y : TotCC D (n + 2),
        shiftCC D n (totCCAdd D (n + 2) x y) =
          totCCAdd D n (shiftCC D n x) (shiftCC D n y)) ∧
      (∀ (r : Rat) (x : TotCC D (n + 2)),
        shiftCC D n (totCCSmul D (n + 2) r x) =
          totCCSmul D n r (shiftCC D n x)) ∧
      (∀ x : TotCC D (n + 3),
        shiftCC D n (deltaCC D (n + 2) x) =
          deltaCC D n (shiftCC D (n + 1) x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    funext p q h
    show _ = deltaCC D n x p q h + deltaCC D n y p q h
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · rw [delta_even D n _ p q h hp, delta_even D n x p q h hp, delta_even D n y p q h hp]
      simp only [totCCAdd, add_def, hom_add]
      abel
    · rw [delta_odd D n _ p q h hp, delta_odd D n x p q h hp, delta_odd D n y p q h hp]
      simp only [totCCAdd, add_def, hom_add]
      abel
  · intro r x
    funext p q h
    show _ = r • deltaCC D n x p q h
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · rw [delta_even D n _ p q h hp, delta_even D n x p q h hp]
      simp only [totCCSmul, smul_def, hom_smul]
      module
    · rw [delta_odd D n _ p q h hp, delta_odd D n x p q h hp]
      simp only [totCCSmul, smul_def, hom_smul]
      module
  · intro x
    funext p q h
    show deltaCC D n (deltaCC D (n + 1) x) p q h = 0
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · have hp1 : (p + 1) % 2 = 1 := by omega
      rw [delta_even D n _ p q h hp, delta_even D (n + 1) x p (q + 1) _ hp,
        delta_odd D (n + 1) x (p + 1) q _ hp1]
      have h1 := osb D q (x (p + 1) (q + 1) (by omega))
      have h2 := otn D q (x (p + 1 + 1) q (by omega))
      simp only [hom_add, hom_sub, hom_neg, b_sq'] at h1 h2 ⊢
      linear_combination (norm := abel) h2 - h1
    · have hp1 : (p + 1) % 2 = 0 := by omega
      rw [delta_odd D n _ p q h hp, delta_odd D (n + 1) x p (q + 1) _ hp,
        delta_even D (n + 1) x (p + 1) q _ hp1]
      have h1 := bn D q (x (p + 1) (q + 1) (by omega))
      have h2 := nto D q (x (p + 1 + 1) q (by omega))
      simp only [hom_add, hom_sub, hom_neg, b'_sq'] at h1 h2 ⊢
      linear_combination (norm := abel) h2 - h1
  · intro x y
    rfl
  · intro r x
    rfl
  · intro x
    funext p q h
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · have hp2 : (p + 2) % 2 = 0 := by omega
      rw [delta_even D n _ p q h hp]
      show deltaCC D (n + 2) x (p + 2) q (by omega) = _
      rw [delta_even D (n + 2) x (p + 2) q _ hp2]
      rfl
    · have hp2 : (p + 2) % 2 = 1 := by omega
      rw [delta_odd D n _ p q h hp]
      show deltaCC D (n + 2) x (p + 2) q (by omega) = _
      rw [delta_odd D (n + 2) x (p + 2) q _ hp2]
      rfl

lemma explicitS_def (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier) :
    explicitS D n x = -(D.lamInv n).toFun ((D.b' n).toFun ((D.lamInv (n + 1)).toFun
      ((D.sigma (n + 1)).toFun ((D.b (n + 1)).toFun x)))) := rfl

lemma cyc_aux (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier)
    (w : (D.C (n + 1)).Carrier) (hw : (D.b (n + 1)).toFun x = w - (D.t (n + 1)).toFun w) :
    ∃ z : (D.C n).Carrier, explicitS D n x = -(D.lamInv n).toFun z ∧
      (D.norm n).toFun ((D.lamInv n).toFun z) = z ∧
      ∃ u : (D.C (n + 1)).Carrier, z = (D.b' n).toFun u := by
  have e2 : (D.norm (n + 1)).toFun ((D.b (n + 1)).toFun x) = 0 := by
    rw [hw]; exact nto D (n + 1) w
  have e1 := ost D (n + 1) ((D.b (n + 1)).toFun x)
  rw [e2, hom_zero, sub_zero] at e1
  have e3 := osb D n
    ((D.lamInv (n + 1)).toFun ((D.sigma (n + 1)).toFun ((D.b (n + 1)).toFun x)))
  rw [e1, b_sq'] at e3
  have e4 := sot D n ((D.b' n).toFun
    ((D.lamInv (n + 1)).toFun ((D.sigma (n + 1)).toFun ((D.b (n + 1)).toFun x))))
  rw [e3, hom_zero, hom_zero] at e4
  refine ⟨_, explicitS_def D n x, ?_, _, rfl⟩
  rw [nlc]
  linear_combination (norm := abel) e4

lemma part2c (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier)
    (hx : IsCyclicCycle D (n + 2) x) : IsCyclicCycle D n (explicitS D n x) := by
  obtain ⟨w, hw⟩ : ∃ w : (D.C (n + 1)).Carrier,
      (D.b (n + 1)).toFun x = oneSubT D (n + 1) w := hx
  rw [oneSubT_def] at hw
  obtain ⟨z, hS, hNz, u, hu⟩ := cyc_aux D n x w hw
  cases n with
  | zero => exact trivial
  | succ m =>
    show ∃ w' : (D.C m).Carrier, (D.b m).toFun (explicitS D (m + 1) x) = oneSubT D m w'
    have hbz : (D.b' m).toFun z = 0 := by
      rw [hu]; exact b'_sq' D m u
    have e6 := bn D m ((D.lamInv (m + 1)).toFun z)
    rw [hNz, hbz] at e6
    have e7 := ost D m ((D.b m).toFun ((D.lamInv (m + 1)).toFun z))
    rw [← e6, hom_zero, sub_zero] at e7
    refine ⟨-(D.lamInv m).toFun ((D.sigma m).toFun
      ((D.b m).toFun ((D.lamInv (m + 1)).toFun z))), ?_⟩
    rw [hS]
    simp only [oneSubT_def, hom_neg]
    linear_combination (norm := abel) e7

lemma part2d (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier)
    (hx : IsCyclicBoundary D (n + 2) x) : IsCyclicBoundary D n (explicitS D n x) := by
  obtain ⟨u, v, rfl⟩ := hx
  refine ⟨(D.lamInv (n + 1)).toFun ((D.b' (n + 1)).toFun v),
    -(D.lamInv n).toFun ((D.sigma n).toFun ((D.b n).toFun
      ((D.lamInv (n + 1)).toFun ((D.b' (n + 1)).toFun v)))), ?_⟩
  have h1 : (D.b (n + 1)).toFun ((D.b (n + 2)).toFun u + (v - (D.t (n + 2)).toFun v)) =
      (D.b' (n + 1)).toFun v - (D.t (n + 1)).toFun ((D.b' (n + 1)).toFun v) := by
    rw [hom_add, b_sq', zero_add]
    exact (osb D (n + 1) v).symm
  have e := ost D n ((D.b n).toFun ((D.lamInv (n + 1)).toFun ((D.b' (n + 1)).toFun v)))
  simp only [explicitS_def, add_def, oneSubT_def]
  rw [h1, sot D (n + 1), hom_sub (D.b' n), b'_sq', zero_sub, ← nlc D (n + 1), bn D n]
  simp only [hom_neg, neg_neg]
  linear_combination (norm := abel) e

lemma part2 (D : GenCyclicData) (n : Nat) :
    (∀ x y : (D.C (n + 2)).Carrier,
        explicitS D n ((D.C (n + 2)).add x y) =
          (D.C n).add (explicitS D n x) (explicitS D n y)) ∧
      (∀ (r : Rat) (x : (D.C (n + 2)).Carrier),
        explicitS D n ((D.C (n + 2)).smul r x) =
          (D.C n).smul r (explicitS D n x)) ∧
      (∀ x : (D.C (n + 2)).Carrier,
        IsCyclicCycle D (n + 2) x → IsCyclicCycle D n (explicitS D n x)) ∧
      (∀ x : (D.C (n + 2)).Carrier,
        IsCyclicBoundary D (n + 2) x → IsCyclicBoundary D n (explicitS D n x)) := by
  refine ⟨?_, ?_, part2c D n, part2d D n⟩
  · intro x y
    simp only [explicitS_def, add_def, hom_add]
    abel
  · intro r x
    simp only [explicitS_def, smul_def, hom_smul]
    module

lemma p3core (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier)
    (y : (D.C (n + 1)).Carrier) (v : (D.C n).Carrier)
    (hA : (D.b (n + 1)).toFun x + (y - (D.t (n + 1)).toFun y) = 0)
    (hB : -(D.b' n).toFun y + (D.norm n).toFun v = 0) :
    IsCyclicCycle D (n + 2) x ∧ CyclicHomologous D n (explicitS D n x) v := by
  constructor
  · show ∃ w : (D.C (n + 1)).Carrier, (D.b (n + 1)).toFun x = oneSubT D (n + 1) w
    refine ⟨-y, ?_⟩
    simp only [oneSubT_def, hom_neg]
    linear_combination (norm := abel) hA
  · show ∃ u' : (D.C (n + 1)).Carrier, ∃ v'' : (D.C n).Carrier,
      qSub (D.C n) (explicitS D n x) v = (D.C n).add ((D.b n).toFun u') (oneSubT D n v'')
    have hA' : (D.b (n + 1)).toFun x = -y - (D.t (n + 1)).toFun (-y) := by
      simp only [hom_neg]
      linear_combination (norm := abel) hA
    have hB' : (D.b' n).toFun y = (D.norm n).toFun v := by
      linear_combination (norm := abel) -hB
    have e1 := ost D n v
    have e2 := ost D n ((D.b n).toFun ((D.lamInv (n + 1)).toFun y))
    refine ⟨-(D.lamInv (n + 1)).toFun y,
      -(D.lamInv n).toFun ((D.sigma n).toFun v) +
        (D.lamInv n).toFun ((D.sigma n).toFun ((D.b n).toFun ((D.lamInv (n + 1)).toFun y))), ?_⟩
    rw [explicitS_def, hA', sot D (n + 1) (-y)]
    simp only [hom_neg, hom_sub, hom_add, qsub_def, add_def, oneSubT_def]
    rw [← nlc D (n + 1) y, bn D n, hB']
    linear_combination (norm := abel) e1 - e2

lemma part3 (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 2))
    (hxi : deltaCC D (n + 1) xi = totCCZero D (n + 1)) :
    IsCyclicCycle D (n + 2) (xi 0 (n + 2) (Nat.zero_add (n + 2))) ∧
      IsCyclicCycle D n (shiftCC D n xi 0 n (Nat.zero_add n)) ∧
      CyclicHomologous D n
        (explicitS D n (xi 0 (n + 2) (Nat.zero_add (n + 2))))
        (shiftCC D n xi 0 n (Nat.zero_add n)) := by
  have h01 : deltaCC D (n + 1) xi 0 (n + 1) (by omega) = 0 :=
    congrFun (congrFun (congrFun hxi 0) (n + 1)) _
  have h1n : deltaCC D (n + 1) xi 1 n (by omega) = 0 :=
    congrFun (congrFun (congrFun hxi 1) n) _
  rw [delta_even D (n + 1) xi 0 (n + 1) _ rfl] at h01
  rw [delta_odd D (n + 1) xi 1 n _ rfl] at h1n
  have core := p3core D n (xi 0 (n + 2) (Nat.zero_add (n + 2))) (xi 1 (n + 1) (by omega))
    (xi 2 n (by omega)) h01 h1n
  refine ⟨core.1, ?_, core.2⟩
  cases n with
  | zero => exact trivial
  | succ m =>
    show ∃ w : (D.C m).Carrier, (D.b m).toFun (xi 2 (m + 1) (by omega)) = oneSubT D m w
    have h2 : deltaCC D (m + 1 + 1) xi 2 m (by omega) = 0 :=
      congrFun (congrFun (congrFun hxi 2) m) _
    rw [delta_even D (m + 1 + 1) xi 2 m _ rfl] at h2
    refine ⟨-(xi (2 + 1) m (by omega)), ?_⟩
    simp only [oneSubT_def, hom_neg]
    linear_combination (norm := abel) h2

lemma loday (D : GenCyclicData) (n : Nat)
    (hl : ∀ (m : Nat) (z : (D.C m).Carrier),
        (D.lam m).toFun z = (D.C m).smul (Int.ofNat (m + 1) : Rat) z)
    (x : (D.C (n + 2)).Carrier) :
    explicitS D n x =
      (D.C n).smul (-(((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹))
        ((D.b' n).toFun ((D.sigma (n + 1)).toFun ((D.b (n + 1)).toFun x))) := by
  have hinv : ∀ (m : Nat) (z : (D.C m).Carrier),
      (D.lamInv m).toFun z = (((m : ℚ) + 1)⁻¹) • z := by
    intro m z
    have h := D.lam_lamInv m z
    rw [hl] at h
    have h' : ((m : ℚ) + 1) • (D.lamInv m).toFun z = z := by
      have hc : ((Int.ofNat (m + 1) : ℤ) : ℚ) = (m : ℚ) + 1 := by
        rw [Int.ofNat_eq_natCast]; push_cast; ring
      rw [← hc]; exact h
    have hc0 : ((m : ℚ) + 1) ≠ 0 := by positivity
    calc (D.lamInv m).toFun z
        = (((m : ℚ) + 1)⁻¹) • (((m : ℚ) + 1) • (D.lamInv m).toFun z) := by
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = (((m : ℚ) + 1)⁻¹) • z := by rw [h']
  have hc1 : ((Int.ofNat (n + 2) : ℤ) : ℚ) = (n : ℚ) + 2 := by
    rw [Int.ofNat_eq_natCast]; push_cast; ring
  have hc2 : ((Int.ofNat (n + 1) : ℤ) : ℚ) = (n : ℚ) + 1 := by
    rw [Int.ofNat_eq_natCast]; push_cast; ring
  have hp1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hp2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  rw [explicitS_def, smul_def, hc1, hc2, hinv n, hinv (n + 1), hom_smul, smul_smul, ← neg_smul]
  congr 1
  push_cast
  field_simp
  ring

lemma part4 (D : GenCyclicData) (sp : DifferentialSplitting D) (n : Nat)
    (x : (D.C (n + 2)).Carrier) :
    explicitS D n x =
        (D.C n).neg ((D.lamInv n).toFun
          ((D.C n).add
            ((D.C n).add
              ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
              ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x))))
            ((D.C n).add
              ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
              ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x)))))) := by
  have hb := sp.b_eq (n + 1) x
  have hb' := sp.b'_eq n
  simp only [add_def] at hb hb'
  simp only [explicitS_def, sigmaTilde, add_def, neg_def, hb, hb', hom_add]

def Q3 : QVec where
  Carrier := ℚ × ℚ × ℚ
  zero := (0, 0, 0)
  add := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  neg := fun a => (-a.1, -a.2.1, -a.2.2)
  smul := fun r a => (r * a.1, r * a.2.1, r * a.2.2)
  add_assoc := fun a b c => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  add_comm := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  zero_add := fun a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  add_zero := fun a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  add_left_neg := fun a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  one_smul := fun a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  mul_smul := fun r s a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  smul_add := fun r a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  add_smul := fun r s a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

def hB : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (0, x.2.2, 0)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring

def hB' : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (x.2.1, 0, 0)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring

def hT : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (x.1, 0, x.2.2)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [Q3]; first | done | ring)
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [Q3]; first | done | ring)

def hN : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (2 * x.1, 0, x.2.2)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring

def hL : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (2 * x.1, x.2.1, x.2.2)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [Q3]; first | done | ring)
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [Q3]; first | done | ring)

def hLi : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (x.1 / 2, x.2.1, x.2.2)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [Q3]; first | done | ring)
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [Q3]; first | done | ring)

def hSg : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (0, x.2.1, 0)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring

def hAlg : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (x.2.2, 0, 0)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring

def hHi : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (-x.2.2, x.2.2, 0)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring

def hZ : QHom Q3 Q3 where
  toFun := fun x : ℚ × ℚ × ℚ => (0 * x.1, 0, 0)
  map_add := fun a b => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring
  map_smul := fun r a => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3] <;> ring

def D5 : GenCyclicData where
  C := fun _ => Q3
  b := fun _ => hB
  b' := fun _ => hB'
  t := fun _ => hT
  norm := fun _ => hN
  lam := fun _ => hL
  lamInv := fun _ => hLi
  sigma := fun _ => hSg
  b_sq := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3, hB]
  b'_sq := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3, hB']
  one_sub_t_b' := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3, qSub, hB, hB', hT] <;> ring
  b'_norm := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [hB, hB', hN]; first | done | ring)
  one_sub_t_norm := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3, qSub, hT, hN] <;> ring
  norm_one_sub_t := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3, qSub, hT, hN] <;> ring
  lam_lamInv := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [hL, hLi]; first | done | ring)
  lamInv_lam := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [hL, hLi]; first | done | ring)
  norm_lamInv_comm := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only [hN, hLi]; first | done | ring)
  one_sub_t_sigmaTilde := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3, qSub, hT, hN, hLi, hSg] <;> ring
  sigmaTilde_one_sub_t := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3, qSub, hT, hN, hLi, hSg] <;> ring

def sp5 : DifferentialSplitting D5 where
  bAlg := fun _ => hAlg
  bHi := fun _ => hHi
  b'Alg := fun _ => hB'
  b'Hi := fun _ => hZ
  b_eq := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [D5, Q3, hB, hAlg, hHi] <;> ring
  b'_eq := fun n x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [D5, Q3, hB', hZ] <;> ring

def xi5 : TotCC D5 2 :=
  fun p _ _ => if p = 0 then ((0 : ℚ), (0 : ℚ), (1 : ℚ)) else
    if p = 1 then ((0 : ℚ), (-1 : ℚ), (0 : ℚ)) else ((-1 / 2 : ℚ), (0 : ℚ), (0 : ℚ))

lemma p5 : ∃ (D : GenCyclicData) (sp : DifferentialSplitting D) (xi : TotCC D 2),
      (∃ z : (D.C 2).Carrier, (sp.bHi 1).toFun z ≠ (D.C 1).zero) ∧
      deltaCC D 1 xi = totCCZero D 1 ∧
      ¬ IsCyclicBoundary D 0 (shiftCC D 0 xi 0 0 rfl) ∧
      explicitS D 0 (xi 0 2 rfl) = shiftCC D 0 xi 0 0 rfl ∧
      (∀ w : (D.C 1).Carrier,
        (sp.bAlg 1).toFun (xi 0 2 rfl) ≠ oneSubT D 1 w) ∧
      ¬ CyclicHomologous D 0 (rawS D 0 (xi 0 2 rfl)) (shiftCC D 0 xi 0 0 rfl) := by
  refine ⟨D5, sp5, xi5, ⟨((0 : ℚ), (0 : ℚ), (1 : ℚ)), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun p : ℚ × ℚ × ℚ => p.2.1) h
    dsimp only [sp5, D5, Q3, hHi] at h'
    norm_num at h'
  · funext p q h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
    · rw [delta_even D5 1 xi5 0 1 h rfl]
      show Q3.add (hB.toFun ((0 : ℚ), (0 : ℚ), (1 : ℚ))) (Q3.add ((0 : ℚ), (-1 : ℚ), (0 : ℚ))
        (Q3.neg (hT.toFun ((0 : ℚ), (-1 : ℚ), (0 : ℚ))))) = Q3.zero
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3, hB, hT] <;> norm_num
    · rw [delta_odd D5 1 xi5 1 0 h rfl]
      show Q3.add (Q3.neg (hB'.toFun ((0 : ℚ), (-1 : ℚ), (0 : ℚ))))
        (hN.toFun ((-1 / 2 : ℚ), (0 : ℚ), (0 : ℚ))) = Q3.zero
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Q3, hB', hN] <;> norm_num
  · rintro ⟨u, v, h⟩
    have h' := congrArg (fun p : ℚ × ℚ × ℚ => p.1) h
    dsimp only [shiftCC, oneSubT, qSub, xi5, D5, Q3, hB, hT] at h'
    norm_num at h'
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [explicitS, sigmaTilde, shiftCC, xi5, D5, Q3, hB, hB', hLi, hSg] <;>
      norm_num
  · intro w h
    have h' := congrArg (fun p : ℚ × ℚ × ℚ => p.1) h
    dsimp only [sp5, oneSubT, qSub, xi5, D5, Q3, hAlg, hT] at h'
    norm_num at h'
  · rintro ⟨u, v, h⟩
    have h' := congrArg (fun p : ℚ × ℚ × ℚ => p.1) h
    dsimp only [rawS, shiftCC, oneSubT, qSub, xi5, D5, Q3, hB, hB', hT, hSg] at h'
    norm_num at h'

end OMA.P_mo_303779

/-- Each Q-vector space gets its Mathlib module structure; the chain-complex identities, the
cycle/boundary preservation and the homology comparison are linear chases through the cyclic
bicomplex relations, and the witness is an explicit three-dimensional model. -/
theorem OMA.solution : type_of% @OMA.S_mo_303779.main :=
  ⟨OMA.P_mo_303779.part1, OMA.P_mo_303779.part2, OMA.P_mo_303779.part3,
    OMA.P_mo_303779.loday, OMA.P_mo_303779.part4, OMA.P_mo_303779.p5⟩
