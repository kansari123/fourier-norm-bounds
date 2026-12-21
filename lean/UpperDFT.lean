import FourierImports

/-! Fourier inversion on a grid of any primitive root of unity. -/

namespace Ostro
open Finset Polynomial

theorem unit_root_norm {M : ℕ} (hM : 0 < M) {ω : ℂ}
    (hω : IsPrimitiveRoot ω M) : ‖ω‖ = 1 := by
  have h : ‖ω‖ ^ M = 1 := by rw [← norm_pow, hω.pow_eq_one, norm_one]
  apply le_antisymm
  · by_contra! ht
    exact (one_lt_pow₀ ht hM.ne').ne h.symm
  · by_contra! ht
    exact (pow_lt_one₀ (norm_nonneg _) ht hM.ne').ne h

theorem inverse_dft (M : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω M) (R : ℂ[X])
    (hR : R.natDegree < M) (j : ℕ) (hj : j < M) :
    (∑ k ∈ range M, R.eval (ω^k) / (ω^k)^j) = (M:ℂ) * R.coeff j := by
  have hM : 0 < M := Nat.zero_lt_of_lt hj
  have hw : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_root_norm hM hω]; exact one_ne_zero)
  have he (i k : ℕ) : (ω^k)^i / (ω^k)^j = (ω^i / ω^j)^k := by
    rw [div_pow, pow_right_comm ω k i, pow_right_comm ω k j]
  simp_rw [eval_eq_sum_range' hR, Finset.sum_div, mul_div_assoc, he]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [div_self (pow_ne_zero j hw)]
    simp [mul_comm]
  · intro i hi hij
    have hne : ω^i / ω^j ≠ 1 := by
      intro h
      exact hij (hω.pow_inj (mem_range.mp hi) hj ((div_eq_one_iff_eq (pow_ne_zero j hw)).mp h))
    have hup : (ω^i / ω^j)^M = 1 := by
      rw [div_pow, pow_right_comm ω i M, pow_right_comm ω j M, hω.pow_eq_one]
      simp
    rw [geom_sum_eq hne, hup, sub_self, zero_div, mul_zero]

theorem grid_sum (M : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω M) (R : ℂ[X])
    (hR : R.natDegree < M) :
    (∑ k ∈ range M, R.eval (ω^k)) = (M:ℂ) * R.eval 0 := by
  simpa [coeff_zero_eq_eval_zero] using inverse_dft M ω hω R hR 0 (Nat.zero_lt_of_lt hR)

theorem coeff_le_cost (M : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω M) (R : ℂ[X])
    (hR : R.natDegree < M) (j : ℕ) (hj : j < M) :
    (M:ℝ) * ‖R.coeff j‖ ≤ ∑ k ∈ range M, ‖R.eval (ω^k)‖ := by
  have hM : 0 < M := Nat.zero_lt_of_lt hj
  rw [← Complex.norm_natCast, ← norm_mul, ← inverse_dft M ω hω R hR j hj]
  apply (norm_sum_le _ _).trans
  simp [norm_div, norm_pow, unit_root_norm hM hω]

end Ostro
