import OMAStatements.S_mo_138244
import Mathlib

namespace OMA.P_mo_138244
open OMA.S_mo_138244

abbrev K := ℚ × ℚ × ℚ × ℚ

def kadd (x y : K) : K := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def kmul (x y : K) : K :=
  (x.1 * y.1 + 2 * x.2.1 * y.2.1 + 2 * x.2.2.1 * y.2.2.1 +
      4 * (x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1) + 4 * x.2.2.2 * y.2.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + 2 * x.2.2.1 * y.2.2.1 +
      2 * (x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1) + 4 * x.2.2.2 * y.2.2.2,
   x.1 * y.2.2.1 + x.2.2.1 * y.1 + 2 * (x.2.1 * y.2.2.2 + x.2.2.2 * y.2.1),
   x.1 * y.2.2.2 + x.2.2.2 * y.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1)

noncomputable def phi (q s : ℝ) (x : K) : ℝ :=
  (x.1 : ℝ) + x.2.1 * q + x.2.2.1 * s + x.2.2.2 * (q * s)

theorem phi_add (q s : ℝ) (x y : K) : phi q s (kadd x y) = phi q s x + phi q s y := by
  simp only [phi, kadd]
  push_cast
  ring

theorem phi_mul {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (x y : K) :
    phi q s (kmul x y) = phi q s x * phi q s y := by
  simp only [phi, kmul]
  push_cast
  linear_combination
    (-((x.2.1 : ℝ) * y.2.1 + ((x.2.1 : ℝ) * y.2.2.2 + x.2.2.2 * y.2.1) * s +
        2 * ((x.2.2.1 : ℝ) * y.2.2.2 + x.2.2.2 * y.2.2.1) +
        (x.2.2.2 : ℝ) * y.2.2.2 * (2 + 2 * q))) * hq -
    ((x.2.2.1 : ℝ) * y.2.2.1 + ((x.2.2.1 : ℝ) * y.2.2.2 + x.2.2.2 * y.2.2.1) * q +
        (x.2.2.2 : ℝ) * y.2.2.2 * q ^ 2) * hs

def kmatMul (A B : Fin 3 → Fin 3 → K) : Fin 3 → Fin 3 → K :=
  fun i j => kadd (kadd (kmul (A i 0) (B 0 j)) (kmul (A i 1) (B 1 j))) (kmul (A i 2) (B 2 j))

def kmatVec (A : Fin 3 → Fin 3 → K) (v : Fin 3 → K) : Fin 3 → K :=
  fun i => kadd (kadd (kmul (A i 0) (v 0)) (kmul (A i 1) (v 1))) (kmul (A i 2) (v 2))

noncomputable def ev (q s : ℝ) (M : Fin 3 → Fin 3 → K) : Fin 3 → Fin 3 → ℝ :=
  fun i j => phi q s (M i j)

noncomputable def evv (q s : ℝ) (v : Fin 3 → K) : Fin 3 → ℝ := fun i => phi q s (v i)

theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro j
  match j with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

theorem fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro j
  match j with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

def TK : Fin 3 → Fin 3 → K
  | 0, 0 => (5, 4, 0, 0)
  | 0, 2 => (0, 0, 2, 2)
  | 1, 1 => (1, 0, 0, 0)
  | 2, 0 => (0, 0, 2, 2)
  | 2, 2 => (5, 4, 0, 0)
  | _, _ => (0, 0, 0, 0)

def TKi : Fin 3 → Fin 3 → K
  | 0, 0 => (5, 4, 0, 0)
  | 0, 2 => (0, 0, -2, -2)
  | 1, 1 => (1, 0, 0, 0)
  | 2, 0 => (0, 0, -2, -2)
  | 2, 2 => (5, 4, 0, 0)
  | _, _ => (0, 0, 0, 0)

def RK : Fin 3 → Fin 3 → K
  | 0, 0 => (0, 1 / 2, 0, 0)
  | 0, 1 => (0, -(1 / 2), 0, 0)
  | 1, 0 => (0, 1 / 2, 0, 0)
  | 1, 1 => (0, 1 / 2, 0, 0)
  | 2, 2 => (1, 0, 0, 0)
  | _, _ => (0, 0, 0, 0)

def RKi : Fin 3 → Fin 3 → K
  | 0, 0 => (0, 1 / 2, 0, 0)
  | 0, 1 => (0, 1 / 2, 0, 0)
  | 1, 0 => (0, -(1 / 2), 0, 0)
  | 1, 1 => (0, 1 / 2, 0, 0)
  | 2, 2 => (1, 0, 0, 0)
  | _, _ => (0, 0, 0, 0)

def IK : Fin 3 → Fin 3 → K
  | 0, 0 => (1, 0, 0, 0)
  | 1, 1 => (1, 0, 0, 0)
  | 2, 2 => (1, 0, 0, 0)
  | _, _ => (0, 0, 0, 0)

def JK : Fin 3 → Fin 3 → K
  | 0, 0 => (1, 0, 0, 0)
  | 1, 1 => (1, 0, 0, 0)
  | 2, 2 => (-1, 0, 0, 0)
  | _, _ => (0, 0, 0, 0)

def GK : Fin 4 → (Fin 3 → Fin 3 → K)
  | 0 => TK
  | 1 => kmatMul RK (kmatMul TK RKi)
  | 2 => kmatMul RK (kmatMul RK (kmatMul TK (kmatMul RKi RKi)))
  | 3 => kmatMul RK (kmatMul RK (kmatMul RK
          (kmatMul TK (kmatMul RKi (kmatMul RKi RKi)))))

def GKi : Fin 4 → (Fin 3 → Fin 3 → K)
  | 0 => TKi
  | 1 => kmatMul RK (kmatMul TKi RKi)
  | 2 => kmatMul RK (kmatMul RK (kmatMul TKi (kmatMul RKi RKi)))
  | 3 => kmatMul RK (kmatMul RK (kmatMul RK
          (kmatMul TKi (kmatMul RKi (kmatMul RKi RKi)))))

def OT : Fin 4 → Fin 3 → K
  | 0, 0 => (0, 0, 2, 2)
  | 0, 1 => (0, 0, 0, 0)
  | 0, 2 => (5, 4, 0, 0)
  | 1, 0 => (0, 0, 2, 1)
  | 1, 1 => (0, 0, 2, 1)
  | 1, 2 => (5, 4, 0, 0)
  | 2, 0 => (0, 0, 0, 0)
  | 2, 1 => (0, 0, 2, 2)
  | 2, 2 => (5, 4, 0, 0)
  | 3, 0 => (0, 0, -2, -1)
  | 3, 1 => (0, 0, 2, 1)
  | 3, 2 => (5, 4, 0, 0)

def OTi : Fin 4 → Fin 3 → K
  | 0, 0 => (0, 0, -2, -2)
  | 0, 1 => (0, 0, 0, 0)
  | 0, 2 => (5, 4, 0, 0)
  | 1, 0 => (0, 0, -2, -1)
  | 1, 1 => (0, 0, -2, -1)
  | 1, 2 => (5, 4, 0, 0)
  | 2, 0 => (0, 0, 0, 0)
  | 2, 1 => (0, 0, -2, -2)
  | 2, 2 => (5, 4, 0, 0)
  | 3, 0 => (0, 0, 2, 1)
  | 3, 1 => (0, 0, -2, -1)
  | 3, 2 => (5, 4, 0, 0)

def V0K : Fin 3 → K
  | 0 => (0, 0, 1, 1)
  | 1 => (0, 0, 1, 0)
  | 2 => (3, 2, 0, 0)

def W0 : Fin 3 → K
  | 0 => (0, 0, -1, -1)
  | 1 => (0, 0, 1, 0)
  | 2 => (3, 2, 0, 0)

def W1 : Fin 3 → K
  | 0 => (0, 0, -1, 0)
  | 1 => (0, 0, -1, -1)
  | 2 => (3, 2, 0, 0)

theorem kinv : ∀ k : Fin 4, ∀ i j : Fin 3, kmatMul (GK k) (GKi k) i j = IK i j := by
  decide +kernel

theorem kinv' : ∀ k : Fin 4, ∀ i j : Fin 3, kmatMul (GKi k) (GK k) i j = IK i j := by
  decide +kernel

theorem krel : ∀ i j : Fin 3,
    kmatMul (GK 0) (kmatMul (GKi 1) (kmatMul (GK 2) (kmatMul (GKi 3)
      (kmatMul (GKi 0) (kmatMul (GK 1) (kmatMul (GKi 2) (GK 3))))))) i j = IK i j := by
  decide +kernel

theorem kmink : ∀ k : Fin 4, ∀ i j : Fin 3,
    kadd (kmul (GK k 0 i) (GK k 0 j)) (kmul (GK k 1 i) (GK k 1 j)) =
      kadd (kmul (GK k 2 i) (GK k 2 j)) (JK i j) := by
  decide +kernel

theorem orb : ∀ (k : Fin 4) (i : Fin 3), GK k i 2 = OT k i := by
  decide +kernel

theorem orbi : ∀ (k : Fin 4) (i : Fin 3), GKi k i 2 = OTi k i := by
  decide +kernel

theorem kw0 : ∀ i : Fin 3, kmatVec (GKi 0) V0K i = W0 i := by
  decide +kernel

theorem kw1 : ∀ i : Fin 3, kmatVec (GKi 1) V0K i = W1 i := by
  decide +kernel

section
variable {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q)
include hq hs

theorem ev_mul (A B : Fin 3 → Fin 3 → K) :
    mat3Mul (ev q s A) (ev q s B) = ev q s (kmatMul A B) := by
  funext i j
  simp only [mat3Mul, ev, kmatMul, phi_add, phi_mul hq hs]

theorem ev_vec (A : Fin 3 → Fin 3 → K) (v : Fin 3 → K) :
    mat3Vec (ev q s A) (evv q s v) = evv q s (kmatVec A v) := by
  funext i
  simp only [mat3Vec, ev, evv, kmatVec, phi_add, phi_mul hq hs]

end

theorem T_eq (q s : ℝ) : bolzaT q s = ev q s TK := by
  funext i j
  revert i j
  refine fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) <;>
    simp [bolzaT, ev, phi, TK] <;> ring

theorem Ti_eq (q s : ℝ) : bolzaTInv q s = ev q s TKi := by
  funext i j
  revert i j
  refine fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) <;>
    simp [bolzaTInv, ev, phi, TKi] <;> ring

theorem R_eq (q s : ℝ) : rot45 q = ev q s RK := by
  funext i j
  revert i j
  refine fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) <;>
    simp [rot45, ev, phi, RK] <;> ring

theorem Ri_eq (q s : ℝ) : rot45Inv q = ev q s RKi := by
  funext i j
  revert i j
  refine fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) <;>
    simp [rot45Inv, ev, phi, RKi] <;> ring

theorem I_eq (q s : ℝ) : ev q s IK = mat3Id := by
  funext i j
  revert i j
  refine fin3_all (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) (fin3_all ?_ ?_ ?_) <;>
    simp [mat3Id, ev, phi, IK]

theorem V0_eq (q s : ℝ) : bolzaV0 q s = evv q s V0K := by
  funext i
  revert i
  refine fin3_all ?_ ?_ ?_ <;> simp [bolzaV0, evv, phi, V0K] <;> ring

theorem orig_vec (q s : ℝ) (M : Fin 3 → Fin 3 → K) :
    mat3Vec (ev q s M) bolzaOrigin = fun i => phi q s (M i 2) := by
  funext i
  simp [mat3Vec, bolzaOrigin, ev]

section
variable {q s : ℝ} (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q)
include hq hs

theorem gen_eq : ∀ k, bolzaGen q s k = ev q s (GK k) := by
  refine fin4_all ?_ ?_ ?_ ?_
  · exact T_eq q s
  · show mat3Mul (rot45 q) (mat3Mul (bolzaT q s) (rot45Inv q)) = _
    simp only [R_eq q s, T_eq q s, Ri_eq q s, ev_mul hq hs]
    rfl
  · show mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (bolzaT q s)
      (mat3Mul (rot45Inv q) (rot45Inv q)))) = _
    simp only [R_eq q s, T_eq q s, Ri_eq q s, ev_mul hq hs]
    rfl
  · show mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (rot45 q)
      (mat3Mul (bolzaT q s) (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (rot45Inv q)))))) = _
    simp only [R_eq q s, T_eq q s, Ri_eq q s, ev_mul hq hs]
    rfl

theorem genInv_eq : ∀ k, bolzaGenInv q s k = ev q s (GKi k) := by
  refine fin4_all ?_ ?_ ?_ ?_
  · exact Ti_eq q s
  · show mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s) (rot45Inv q)) = _
    simp only [R_eq q s, Ti_eq q s, Ri_eq q s, ev_mul hq hs]
    rfl
  · show mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s)
      (mat3Mul (rot45Inv q) (rot45Inv q)))) = _
    simp only [R_eq q s, Ti_eq q s, Ri_eq q s, ev_mul hq hs]
    rfl
  · show mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (rot45 q)
      (mat3Mul (bolzaTInv q s) (mat3Mul (rot45Inv q) (mat3Mul (rot45Inv q) (rot45Inv q)))))) = _
    simp only [R_eq q s, Ti_eq q s, Ri_eq q s, ev_mul hq hs]
    rfl

theorem mink_pres (M : Fin 3 → Fin 3 → K)
    (h : ∀ i j : Fin 3, kadd (kmul (M 0 i) (M 0 j)) (kmul (M 1 i) (M 1 j)) =
      kadd (kmul (M 2 i) (M 2 j)) (JK i j)) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (ev q s M) u) (mat3Vec (ev q s M) v) = minkInner u v := by
  have e' : ∀ (i j : Fin 3) (c : ℝ), phi q s (JK i j) = c →
      phi q s (M 0 i) * phi q s (M 0 j) + phi q s (M 1 i) * phi q s (M 1 j) =
        phi q s (M 2 i) * phi q s (M 2 j) + c := by
    intro i j c hc
    have h2 := congrArg (phi q s) (h i j)
    rw [phi_add, phi_add, phi_mul hq hs, phi_mul hq hs, phi_mul hq hs, hc] at h2
    exact h2
  simp only [minkInner, mat3Vec, ev]
  linear_combination u 0 * v 0 * e' 0 0 (1) (by simp [JK, phi]) + u 0 * v 1 * e' 0 1 (0) (by simp [JK, phi]) + u 0 * v 2 * e' 0 2 (0) (by simp [JK, phi]) + u 1 * v 0 * e' 1 0 (0) (by simp [JK, phi]) + u 1 * v 1 * e' 1 1 (1) (by simp [JK, phi]) + u 1 * v 2 * e' 1 2 (0) (by simp [JK, phi]) + u 2 * v 0 * e' 2 0 (0) (by simp [JK, phi]) + u 2 * v 1 * e' 2 1 (0) (by simp [JK, phi]) + u 2 * v 2 * e' 2 2 (-1) (by simp [JK, phi])

theorem part1a (k : Fin 4) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGen q s k) u) (mat3Vec (bolzaGen q s k) v) = minkInner u v := by
  rw [gen_eq hq hs]
  exact mink_pres hq hs (GK k) (kmink k) u v

theorem part1b (k : Fin 4) :
    mat3Mul (bolzaGen q s k) (bolzaGenInv q s k) = mat3Id ∧
      mat3Mul (bolzaGenInv q s k) (bolzaGen q s k) = mat3Id := by
  rw [gen_eq hq hs, genInv_eq hq hs, ev_mul hq hs, ev_mul hq hs,
    (funext fun i => funext fun j => kinv k i j : kmatMul (GK k) (GKi k) = IK),
    (funext fun i => funext fun j => kinv' k i j : kmatMul (GKi k) (GK k) = IK), I_eq]
  exact ⟨rfl, rfl⟩

theorem part1c :
    mat3Mul (bolzaGen q s 0) (mat3Mul (bolzaGenInv q s 1) (mat3Mul (bolzaGen q s 2)
      (mat3Mul (bolzaGenInv q s 3) (mat3Mul (bolzaGenInv q s 0) (mat3Mul (bolzaGen q s 1)
        (mat3Mul (bolzaGenInv q s 2) (bolzaGen q s 3))))))) = mat3Id := by
  simp only [gen_eq hq hs, genInv_eq hq hs, ev_mul hq hs]
  rw [(funext fun i => funext fun j => krel i j : kmatMul (GK 0) _ = IK), I_eq]

theorem dir8 (p : Fin 3 → ℝ) : inDirichlet q s p ↔
    (((2 * s + 2 * (q * s)) * p 0 ≤ (4 + 4 * q) * p 2 ∧
        -((2 * s + 2 * (q * s)) * p 0) ≤ (4 + 4 * q) * p 2) ∧
      ((2 * s + q * s) * (p 0 + p 1) ≤ (4 + 4 * q) * p 2 ∧
        -((2 * s + q * s) * (p 0 + p 1)) ≤ (4 + 4 * q) * p 2) ∧
      ((2 * s + 2 * (q * s)) * p 1 ≤ (4 + 4 * q) * p 2 ∧
        -((2 * s + 2 * (q * s)) * p 1) ≤ (4 + 4 * q) * p 2) ∧
      ((2 * s + q * s) * (p 1 - p 0) ≤ (4 + 4 * q) * p 2 ∧
        -((2 * s + q * s) * (p 1 - p 0)) ≤ (4 + 4 * q) * p 2)) := by
  unfold inDirichlet
  have e0 : -minkInner p bolzaOrigin = p 2 := by simp [minkInner, bolzaOrigin]
  simp only [e0]
  simp only [gen_eq hq hs, genInv_eq hq hs, orig_vec, minkInner, orb, orbi]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [OT, OTi, phi] at h0 h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · intro h
    refine fin4_all ?_ ?_ ?_ ?_ <;> simp [OT, OTi, phi] <;> constructor <;>
      linarith [h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.1.2, h.2.2.2.1, h.2.2.2.2]

end

end OMA.P_mo_138244

namespace OMA.P_mo_138244
open OMA.S_mo_138244

theorem core {q s P a b : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs : s ^ 2 = 2 + 2 * q)
    (hs0 : 0 < s) (hb : 0 ≤ b) (hab : b ≤ a) (hP : 0 < P) (h1 : s * a ≤ 2 * P)
    (h3 : s * (a + b) ≤ 2 * q * P) (hH : a ^ 2 + b ^ 2 = P ^ 2 - 1) :
    P ≤ 3 + 2 * q ∧ (P = 3 + 2 * q → a = (1 + q) * s ∧ b = s) := by
  have hq1 : 7 / 5 < q := by nlinarith
  have hq2 : q < 3 / 2 := by nlinarith
  have hsab : s * b ≤ s * a := mul_le_mul_of_nonneg_left hab hs0.le
  have hsb : 0 ≤ s * b := mul_nonneg hs0.le hb
  have hp1 : 0 < P * (2 - q) := mul_pos hP (by linarith)
  have hp2 : 0 < P * (q - 1) := mul_pos hP (by linarith)
  have f1 : 0 < 4 * P - 2 * q * P + s * a - s * b := by linarith
  have f2 : 0 < 2 * q * P - 2 * P + s * b := by linarith
  have hT1 : 0 ≤ (2 * P - s * a) * (4 * P - 2 * q * P + s * a - s * b) :=
    mul_nonneg (by linarith) f1.le
  have hT2 : 0 ≤ (2 * q * P - s * a - s * b) * (2 * q * P - 2 * P + s * b) :=
    mul_nonneg (by linarith) f2.le
  have hid : (2 * P - s * a) * (4 * P - 2 * q * P + s * a - s * b) +
      (2 * q * P - s * a - s * b) * (2 * q * P - 2 * P + s * b) =
      P ^ 2 * (14 - 10 * q) + 2 + 2 * q := by
    linear_combination (4 * P ^ 2) * hq - (a ^ 2 + b ^ 2) * hs - (2 + 2 * q) * hH
  have hV : (3 + 2 * q) ^ 2 * (10 * q - 14) = 2 + 2 * q := by
    linear_combination (40 * q + 64) * hq
  have hle : P ^ 2 * (10 * q - 14) ≤ (3 + 2 * q) ^ 2 * (10 * q - 14) := by
    rw [hV]
    linarith
  have hPV : P ≤ 3 + 2 * q := by
    by_contra hc
    push_neg at hc
    have h5 : (3 + 2 * q) ^ 2 < P ^ 2 := by nlinarith
    have h6 := mul_lt_mul_of_pos_right h5 (by linarith : (0 : ℝ) < 10 * q - 14)
    linarith
  refine ⟨hPV, fun hE => ?_⟩
  have hz : P ^ 2 * (14 - 10 * q) + 2 + 2 * q = 0 := by
    rw [hE]
    linear_combination (-1 : ℝ) * hV
  have t1 : (2 * P - s * a) * (4 * P - 2 * q * P + s * a - s * b) = 0 := by linarith
  have t2 : (2 * q * P - s * a - s * b) * (2 * q * P - 2 * P + s * b) = 0 := by linarith
  have e1 : 2 * P - s * a = 0 := by
    rcases mul_eq_zero.mp t1 with h | h
    · exact h
    · exact absurd h (ne_of_gt f1)
  have e2 : 2 * q * P - s * a - s * b = 0 := by
    rcases mul_eq_zero.mp t2 with h | h
    · exact h
    · exact absurd h (ne_of_gt f2)
  constructor
  · apply mul_left_cancel₀ (ne_of_gt hs0)
    linear_combination (-1 : ℝ) * e1 + 2 * hE - (1 + q) * hs - 2 * hq
  · apply mul_left_cancel₀ (ne_of_gt hs0)
    linear_combination (-1 : ℝ) * e2 + e1 + 2 * (q - 1) * hE - hs + 4 * hq

section
variable {q s : ℝ} (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs : s ^ 2 = 2 + 2 * q) (hs0 : 0 < s)
include hq hq0 hs hs0

theorem dir3 (p : Fin 3 → ℝ) : inDirichlet q s p ↔
    (s * |p 0| ≤ 2 * p 2 ∧ s * |p 1| ≤ 2 * p 2 ∧ s * (|p 0| + |p 1|) ≤ 2 * q * p 2) := by
  rw [dir8 hq hs]
  have hq1 : 1 < q := by nlinarith
  have hq2 : q < 2 := by nlinarith
  have z0 : q ^ 2 * (s * p 0) = 2 * (s * p 0) := by rw [hq]
  have z1 : q ^ 2 * (s * p 1) = 2 * (s * p 1) := by rw [hq]
  have z2 : q ^ 2 * p 2 = 2 * p 2 := by rw [hq]
  have a1 : (0 : ℝ) ≤ q - 1 := by linarith
  have a2 : (0 : ℝ) ≤ 2 - q := by linarith
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩
    have m1 := mul_le_mul_of_nonneg_left h1 a1
    have m2 := mul_le_mul_of_nonneg_left h2 a1
    have m5 := mul_le_mul_of_nonneg_left h5 a1
    have m6 := mul_le_mul_of_nonneg_left h6 a1
    have m3 := mul_le_mul_of_nonneg_left h3 a2
    have m4 := mul_le_mul_of_nonneg_left h4 a2
    have m7 := mul_le_mul_of_nonneg_left h7 a2
    have m8 := mul_le_mul_of_nonneg_left h8 a2
    refine ⟨?_, ?_, ?_⟩
    · rcases abs_cases (p 0) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    · rcases abs_cases (p 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    · rcases abs_cases (p 0) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases abs_cases (p 1) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith
  · rintro ⟨g1, g2, g3⟩
    have x1 : s * p 0 ≤ s * |p 0| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
    have x2 : s * (-p 0) ≤ s * |p 0| := mul_le_mul_of_nonneg_left (neg_le_abs _) hs0.le
    have y1 : s * p 1 ≤ s * |p 1| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
    have y2 : s * (-p 1) ≤ s * |p 1| := mul_le_mul_of_nonneg_left (neg_le_abs _) hs0.le
    have b1 : (0 : ℝ) ≤ 2 + 2 * q := by linarith
    have b2 : (0 : ℝ) ≤ 2 + q := by linarith
    have c1 := mul_le_mul_of_nonneg_left (by linarith : s * p 0 ≤ 2 * p 2) b1
    have c2 := mul_le_mul_of_nonneg_left (by linarith : -(s * p 0) ≤ 2 * p 2) b1
    have c3 := mul_le_mul_of_nonneg_left (by linarith : s * p 1 ≤ 2 * p 2) b1
    have c4 := mul_le_mul_of_nonneg_left (by linarith : -(s * p 1) ≤ 2 * p 2) b1
    have d1 := mul_le_mul_of_nonneg_left (by linarith : s * p 0 + s * p 1 ≤ 2 * q * p 2) b2
    have d2 := mul_le_mul_of_nonneg_left (by linarith : -(s * p 0) - s * p 1 ≤ 2 * q * p 2) b2
    have d3 := mul_le_mul_of_nonneg_left (by linarith : s * p 1 - s * p 0 ≤ 2 * q * p 2) b2
    have d4 := mul_le_mul_of_nonneg_left (by linarith : s * p 0 - s * p 1 ≤ 2 * q * p 2) b2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem vert_ok (p : Fin 3 → ℝ) (hv : isBolzaVertex q s p) : onH2 p ∧ inDirichlet q s p := by
  obtain ⟨h2, hv⟩ := hv
  have k1 : s * ((1 + q) * s) = 6 + 4 * q := by linear_combination (1 + q) * hs + 2 * hq
  have k2 : s * s = 2 + 2 * q := by linear_combination hs
  have k3 : 2 * q * (3 + 2 * q) = 6 * q + 8 := by linear_combination 4 * hq
  have hx : p 0 ^ 2 = |p 0| ^ 2 := (sq_abs _).symm
  have hy : p 1 ^ 2 = |p 1| ^ 2 := (sq_abs _).symm
  refine ⟨⟨?_, by rw [h2]; linarith⟩, ?_⟩
  · simp only [minkInner]
    rcases hv with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0] at hx <;> rw [e1] at hy <;>
      linear_combination hx + hy + ((1 + q) ^ 2 + 1) * hs + (2 * q + 2) * hq -
        (p 2 + 3 + 2 * q) * h2
  · rw [dir3 hq hq0 hs hs0, h2]
    rcases hv with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1] <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem part3 (p : Fin 3 → ℝ) (hH : onH2 p) (hD : inDirichlet q s p) :
    -minkInner p bolzaOrigin ≤ 3 + 2 * q ∧
      (-minkInner p bolzaOrigin = 3 + 2 * q ↔ isBolzaVertex q s p) := by
  have e0 : -minkInner p bolzaOrigin = p 2 := by simp [minkInner, bolzaOrigin]
  rw [e0]
  obtain ⟨g1, g2, g3⟩ := (dir3 hq hq0 hs hs0 p).mp hD
  obtain ⟨hm, hP⟩ := hH
  simp only [minkInner] at hm
  have hx : |p 0| ^ 2 = p 0 ^ 2 := sq_abs _
  have hy : |p 1| ^ 2 = p 1 ^ 2 := sq_abs _
  rcases le_total |p 1| |p 0| with hab | hab
  · obtain ⟨c1, c2⟩ := core hq hq0 hs hs0 (abs_nonneg _) hab hP g1 g3 (by linarith)
    exact ⟨c1, fun h => ⟨h, Or.inl (c2 h)⟩, fun h => h.1⟩
  · obtain ⟨c1, c2⟩ := core hq hq0 hs hs0 (abs_nonneg _) hab hP g2 (by linarith) (by linarith)
    exact ⟨c1, fun h => ⟨h, Or.inr ⟨(c2 h).2, (c2 h).1⟩⟩, fun h => h.1⟩

theorem part2bc : isBolzaVertex q s (bolzaV0 q s) ∧
    isBolzaVertex q s (mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s)) ∧
    isBolzaVertex q s (mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s)) := by
  have hpos : 0 < (1 + q) * s := mul_pos (by linarith) hs0
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, Or.inl ⟨abs_of_pos hpos, abs_of_pos hs0⟩⟩
  · rw [genInv_eq hq hs, V0_eq, ev_vec hq hs, (funext kw0 : kmatVec (GKi 0) V0K = W0)]
    have a0 : evv q s W0 0 = -((1 + q) * s) := by
      simp [evv, W0, phi]
      ring
    have a1 : evv q s W0 1 = s := by simp [evv, W0, phi]
    have a2 : evv q s W0 2 = 3 + 2 * q := by simp [evv, W0, phi]
    exact ⟨a2, Or.inl ⟨by rw [a0, abs_neg, abs_of_pos hpos], by rw [a1, abs_of_pos hs0]⟩⟩
  · rw [genInv_eq hq hs, V0_eq, ev_vec hq hs, (funext kw1 : kmatVec (GKi 1) V0K = W1)]
    have a0 : evv q s W1 0 = -s := by simp [evv, W1, phi]
    have a1 : evv q s W1 1 = -((1 + q) * s) := by
      simp [evv, W1, phi]
      ring
    have a2 : evv q s W1 2 = 3 + 2 * q := by simp [evv, W1, phi]
    exact ⟨a2, Or.inr ⟨by rw [a0, abs_neg, abs_of_pos hs0],
      by rw [a1, abs_neg, abs_of_pos hpos]⟩⟩

theorem part4 : onH2 (bolzaM0 q s) ∧ inDirichlet q s (bolzaM0 q s) ∧
    onH2 (bolzaM2 q s) ∧ inDirichlet q s (bolzaM2 q s) ∧
    -minkInner (bolzaM0 q s) bolzaOrigin = 1 + q ∧
    -minkInner (bolzaM2 q s) bolzaOrigin = 1 + q ∧
    -minkInner (bolzaM0 q s) (bolzaM2 q s) = 3 + 2 * q ∧
    -minkInner (bolzaM0 q s) (bolzaM2 q s) = -minkInner bolzaOrigin (bolzaV0 q s) := by
  have k2 : s * s = 2 + 2 * q := by linear_combination hs
  have k3 : q * q = 2 := by linear_combination hq
  have ha : |s| = s := abs_of_pos hs0
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [minkInner, bolzaM0]
    linear_combination hs - hq
  · show 0 < 1 + q
    linarith
  · rw [dir3 hq hq0 hs hs0]
    simp only [bolzaM0, abs_zero, ha]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · simp [minkInner, bolzaM2]
    linear_combination hs - hq
  · show 0 < 1 + q
    linarith
  · rw [dir3 hq hq0 hs hs0]
    simp only [bolzaM2, abs_zero, ha]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · simp [minkInner, bolzaM0, bolzaOrigin]
  · simp [minkInner, bolzaM2, bolzaOrigin]
  · simp [minkInner, bolzaM0, bolzaM2]
    linear_combination hq
  · simp [minkInner, bolzaM0, bolzaM2, bolzaOrigin, bolzaV0]
    linear_combination hq

end

end OMA.P_mo_138244

/-- Encode entries in the basis 1, q, s, qs over ℚ, verify all matrix identities by kernel
computation there, and reduce the Dirichlet octagon to three absolute-value inequalities. -/
theorem OMA.solution : type_of% @OMA.S_mo_138244.main := by
  intro q s hq hq0 hs hs0
  exact ⟨⟨fun k u v => OMA.P_mo_138244.part1a hq hs k u v,
      fun k => OMA.P_mo_138244.part1b hq hs k, OMA.P_mo_138244.part1c hq hs⟩,
    ⟨fun p hp => OMA.P_mo_138244.vert_ok hq hq0 hs hs0 p hp,
      OMA.P_mo_138244.part2bc hq hq0 hs hs0⟩,
    fun p h1 h2 => OMA.P_mo_138244.part3 hq hq0 hs hs0 p h1 h2,
    OMA.P_mo_138244.part4 hq hq0 hs hs0⟩
