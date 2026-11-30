import OMAReductions.R_oeis_a185104_R1

-- Credit: @eltociear
-- Lucas primality test with witness 3: R19 = 1111111111111111111 and R19 - 1 = 2·3²·5·7·11·13·19·37·52579·333667. The powers 3^(R19-1) = 1 and 3^((R19-1)/q) ≠ 1 for each prime q of that factorization are evaluated in ZMod R19 by reduce_mod_char (binary powering).

namespace EltQ_oeis_a185104_R1

theorem r19 : Nat.Prime 1111111111111111111 := by
  refine lucas_primality _ (3 : ZMod 1111111111111111111) ?_ fun q hq hqd => ?_
  · norm_num
    reduce_mod_char
  · have hfac : (1111111111111111111 - 1 : ℕ) =
        2 * 3 ^ 2 * 5 * 7 * 11 * 13 * 19 * 37 * 52579 * 333667 := by norm_num
    rw [hfac] at hqd
    have key : ∀ r : ℕ, r.Prime → q ∣ r → q = r := fun r hr h =>
      (Nat.prime_dvd_prime_iff_eq hq hr).mp h
    simp only [hq.dvd_mul, or_assoc] at hqd
    rcases hqd with h|h|h|h|h|h|h|h|h|h <;> (try replace h := hq.dvd_of_dvd_pow h) <;>
      (obtain rfl := key _ (by norm_num) h) <;> norm_num <;> reduce_mod_char <;> decide

end EltQ_oeis_a185104_R1

open OMA.S_oeis_a185104 in
theorem OMA.solution : OMA.R_oeis_a185104_R1.H1 := by
  show (repunit 19).Prime
  rw [show repunit 19 = 1111111111111111111 by norm_num [repunit]]
  exact EltQ_oeis_a185104_R1.r19
