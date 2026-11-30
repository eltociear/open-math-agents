import OMAReductions.R_oeis_a327295_R1

-- Credit: @eltociear
-- Write p = a + 2, q = b + 2. Then p q - 1 = (a + 1)(b + 1) + (a + b + 2), so (p - 1)(q - 1) divides
-- a + b + 2 > 0, hence (a + 1)(b + 1) ≤ a + b + 2, i.e. a b ≤ 1. If a = 0 then b + 1 ∣ b + 2 forces
-- b = 0, i.e. p = q = 2; symmetrically for b = 0; and a = b = 1 gives p = q = 3. All contradict p ≠ q.

theorem OMA.solution : OMA.R_oeis_a327295_R1.H1 := by
  intro p q hp hq hne hd
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 2 := ⟨q - 2, by have := hq.two_le; omega⟩
  have e1 : a + 2 - 1 = a + 1 := by omega
  have e2 : b + 2 - 1 = b + 1 := by omega
  have e3 : (a + 2) * (b + 2) - 1 = (a + 1) * (b + 1) + (a + b + 2) := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [e1, e2, e3] at hd
  have hd' : (a + 1) * (b + 1) ∣ a + b + 2 := (Nat.dvd_add_right (dvd_refl _)).mp hd
  have hle := Nat.le_of_dvd (by omega) hd'
  have hab : a * b ≤ 1 := by nlinarith
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have h1 : b + 1 ∣ (b + 1) + 1 := by simpa [add_assoc, add_comm, add_left_comm] using hd'
    have h2 : b + 1 ∣ 1 := (Nat.dvd_add_right (dvd_refl _)).mp h1
    have : b = 0 := by have := Nat.le_of_dvd (by norm_num) h2; omega
    subst this
    exact hne rfl
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    have h1 : a + 1 ∣ (a + 1) + 1 := by simpa [add_assoc, add_comm, add_left_comm] using hd'
    have h2 : a + 1 ∣ 1 := (Nat.dvd_add_right (dvd_refl _)).mp h1
    have : a = 0 := by have := Nat.le_of_dvd (by norm_num) h2; omega
    omega
  have ha1 : a = 1 := by nlinarith
  have hb1 : b = 1 := by nlinarith
  subst ha1 hb1
  exact hne rfl
