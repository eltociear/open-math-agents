import OMAStatements.S_mo_275674
import Mathlib
/-- Alternating forms are k(xv−yu), which are invariant; for the multipliers the norm identity gives (a²+m²b²)(c²+n²d²)=1, so b=d=0, a²=c²=1, hence m ∣ n and n ∣ m. -/
theorem OMA.solution : type_of% @OMA.S_mo_275674.main := by
  refine ⟨fun a b c d => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have h10 := h 1 0
    have h01 := h 0 1
    have h11 := h 1 1
    simp only [OMA.S_mo_275674.form] at h10 h01 h11
    have ha : a = 0 := by linarith
    have hd : d = 0 := by linarith
    have hc : c = -b := by linarith
    subst ha hd hc
    refine ⟨b, fun x y u v => ?_, fun n x y u v => ?_⟩ <;>
      simp only [OMA.S_mo_275674.form] <;> ring
  · obtain ⟨k, hk, -⟩ := h
    intro x y
    rw [hk]; ring
  · intro n m a b c d hn hm hc1 hc2 h1 h2
    have hid : (a*c - m*b*n*d)^2 + (a*n*d + m*b*c)^2 = (a^2+m^2*b^2)*(c^2+n^2*d^2) := by ring
    rw [h1, h2] at hid
    have hP : 0 ≤ a^2+m^2*b^2 := by positivity
    have hQ : 0 ≤ c^2+n^2*d^2 := by positivity
    have hPQ : (a^2+m^2*b^2)*(c^2+n^2*d^2) = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hPQ with ⟨e1, e2⟩ | ⟨e1, -⟩
    · have hb : b = 0 := by
        by_contra hb
        have : 0 < b^2 := by positivity
        nlinarith [sq_nonneg a, mul_le_mul_of_nonneg_right (show (4:ℤ) ≤ m^2 by nlinarith) this.le]
      have hd : d = 0 := by
        by_contra hd
        have : 0 < d^2 := by positivity
        nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_right (show (4:ℤ) ≤ n^2 by nlinarith) this.le]
      subst hb hd
      obtain ⟨u, v, -, hv⟩ := hc1 0 1
      obtain ⟨u', v', -, hv'⟩ := hc2 0 1
      have hmn : m ∣ n := ⟨a * v, by
        have : a * n = m * v := by rw [← hv]; ring
        calc n = a * (a * n) := by nlinarith
          _ = m * (a * v) := by rw [this]; ring⟩
      have hnm : n ∣ m := ⟨c * v', by
        have : c * m = n * v' := by rw [← hv']; ring
        calc m = c * (c * m) := by nlinarith
          _ = n * (c * v') := by rw [this]; ring⟩
      exact Int.dvd_antisymm (by omega) (by omega) hnm hmn
    · linarith
