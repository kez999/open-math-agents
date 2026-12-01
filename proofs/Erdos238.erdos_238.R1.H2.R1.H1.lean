import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1

/-!
# Capped dyadic windows

Each fixed multiple of the squared logarithm eventually fits below both caps.
-/

-- Credit: @kez999

open Filter

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H2_R1.H1 := by
  intro A hA
  obtain ⟨a, ha⟩ := exists_nat_gt A
  refine ⟨a, by exact_mod_cast hA.trans ha, ?_⟩
  have asym := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (by positivity : 0 < (4 * A)⁻¹)
  filter_upwards [asym, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_nonneg hx1
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)), id_eq, abs_of_pos hx0] at hx
  apply le_min
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    apply (Nat.le_floor_iff hx0.le).mpr
    push_cast
    have bound := Nat.floor_le (mul_nonneg hA.le (sq_nonneg (Real.log x)))
    have lin : Real.log x ^ 2 * (4 * A) ≤ x := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * A)).mp
      simpa [div_eq_inv_mul] using hx
    nlinarith [mul_le_mul_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 4)]
  · let k := Nat.log 2 (⌊x⌋₊ + 1) + 1
    have hdy : ⌊x⌋₊ + 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) _
    have hxdy : x < (2 : ℝ)^k := (Nat.lt_floor_add_one x).trans (by exact_mod_cast hdy)
    have hl : Real.log x ≤ (k : ℝ) := by
      have h := Real.log_le_log hx0 hxdy.le
      rw [Real.log_pow] at h
      have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      exact h.trans (by simpa using mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k))
    apply Nat.floor_le_of_le
    change A * Real.log x ^ 2 ≤ ((a * k^2 : ℕ) : ℝ)
    push_cast
    exact mul_le_mul ha.le (pow_le_pow_left₀ hlog hl 2) (sq_nonneg _) (Nat.cast_nonneg a)
