import OMAReductions.R_oeis_a193072_R2

-- Credit: @kez999

open Finset ArithmeticFunction OMA.S_oeis_a193072

private theorem prime_not_dvd_sum (p : ℕ) (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ ∑ i ∈ range (n + 1), p ^ i := by
  induction n with
  | zero => simpa using hp.not_dvd_one
  | succ n ih =>
    rw [sum_range_succ]
    exact fun h => ih ((Nat.dvd_add_iff_left (dvd_pow_self p (by omega : n + 1 ≠ 0))).mpr h)

theorem OMA.solution : OMA.R_oeis_a193072_R2.H1 := by
  intro N h
  obtain ⟨odd, reduced, composite, notPrime⟩ := h
  constructor
  · by_contra! small
    interval_cases N <;> simp_all
  · intro power
    obtain ⟨p, e, hp, _, rfl⟩ := (isPrimePow_nat_iff N).mp power
    rw [← pow_mul] at reduced notPrime
    have cop : (sigma 1 (p ^ (e * 2))).Coprime p := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      rw [sigma_one_apply_prime_pow hp]
      exact prime_not_dvd_sum p hp _
    exact notPrime (by simpa [(cop.pow_right (e * 2)).gcd_eq_one] using reduced)
