import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace ProjectiveMomentLifting.Orbit

def power (p a : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | m+1, n => ((power p a m (n/2))^2 * a^(n%2))%p

theorem power_spec (p a m n : Nat) (h : n < 2^m) :
    (power p a m n : ZMod p) = (a : ZMod p)^n := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, power]
  | succ m ih =>
    rw [pow_succ] at h
    rw [power, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ (by omega), ← pow_mul, ← pow_add]
    congr 1
    omega


theorem power_one {p a n : Nat} (hn : n < 2^48) (h : power p a 48 n = 1) :
    (a : ZMod p)^n = 1 := by rw [← power_spec p a 48 n hn,h,Nat.cast_one]

theorem power_ne {p a n : Nat} (hn : n < 2^48)
    (h : power p a 48 n % p ≠ 1 % p) : (a : ZMod p)^n ≠ 1 := by
  rw [← power_spec p a 48 n hn, ← Nat.cast_one (R := ZMod p),
    ne_eq, ZMod.natCast_eq_natCast_iff]
  exact h

set_option maxHeartbeats 2000000

theorem prime49 : Nat.Prime 4363953127297 := by
  apply lucas_primality 4363953127297 ((5 : Nat) : ZMod 4363953127297)
  · exact power_one (by decide +kernel) (by decide +kernel)
  intro q hq hd
  have he : 4363953127297 - 1 = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 7 * 7 * 127 * 337 * 5419 := by decide +kernel
  rw [he] at hd
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h127 : Nat.Prime 127 := by norm_num
  have h337 : Nat.Prime 337 := by norm_num
  have h5419 : Nat.Prime 5419 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq h2, Nat.prime_dvd_prime_iff_eq hq h3, Nat.prime_dvd_prime_iff_eq hq h7, Nat.prime_dvd_prime_iff_eq hq h127, Nat.prime_dvd_prime_iff_eq hq h337, Nat.prime_dvd_prime_iff_eq hq h5419, or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact power_ne (by decide +kernel) (by decide +kernel)

theorem prime76 : Nat.Prime 24517014940753 := by
  apply lucas_primality 24517014940753 ((15 : Nat) : ZMod 24517014940753)
  · exact power_one (by decide +kernel) (by decide +kernel)
  intro q hq hd
  have he : 24517014940753 - 1 = 2 * 2 * 2 * 2 * 3 * 17 * 19 * 2309 * 684857 := by decide +kernel
  rw [he] at hd
  have h2 : Nat.Prime 2 := by norm_num
  have h3 : Nat.Prime 3 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  have h2309 : Nat.Prime 2309 := by norm_num
  have h684857 : Nat.Prime 684857 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq h2, Nat.prime_dvd_prime_iff_eq hq h3, Nat.prime_dvd_prime_iff_eq hq h17, Nat.prime_dvd_prime_iff_eq hq h19, Nat.prime_dvd_prime_iff_eq hq h2309, Nat.prime_dvd_prime_iff_eq hq h684857, or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact power_ne (by decide +kernel) (by decide +kernel)

end ProjectiveMomentLifting.Orbit
