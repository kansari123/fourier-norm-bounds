import EMultiBase

noncomputable section
namespace Carrier
open MeasureTheory Real Finset
open scoped ComplexConjugate

def z (j : ℕ) (t : ℝ) : ℂ := Complex.exp (↑((j:ℝ) * Real.pi * t) * Complex.I)
def μ (N : ℕ) (t : ℝ) : ℂ := (N:ℂ)⁻¹ * ∑ j ∈ Finset.range N, z j t

theorem z_cont (j : ℕ) : Continuous (z j) := by unfold z; fun_prop
theorem μ_cont (N : ℕ) : Continuous (μ N) := by unfold μ z; fun_prop
theorem z_norm (j : ℕ) (t : ℝ) : ‖z j t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem μ_bound {N : ℕ} (hN : 0<N) (t : ℝ) : ‖μ N t‖ ≤ 1 := by
  unfold μ
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : (0:ℝ) ≤ (N:ℝ)⁻¹)).trans
  simp [z_norm, inv_mul_cancel₀ (by positivity : (N:ℝ) ≠ 0)]

theorem aligned {N j : ℕ} (hj : j<N) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (1/(3*(N:ℝ)))) : 1/2 ≤ (z j t).re := by
  have hN : 0 < N := Nat.zero_lt_of_lt hj
  have hjN : (j:ℝ) < (N:ℝ) := by exact_mod_cast hj
  have ht0 := ht.1
  have ht1 := (le_div_iff₀ (by positivity : 0 < 3 * (N:ℝ))).mp ht.2
  have hle : (j:ℝ)*π*t ≤ π/3 := by
    have hq : (j:ℝ)*t ≤ 1/3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hq pi_pos.le]
  have hatom := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [pi_pos]) hle
  rw [cos_pi_div_three] at hatom
  rw [z,Complex.exp_ofReal_mul_I_re]
  exact hatom

end Carrier
end
