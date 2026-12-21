import CarrierBase

noncomputable section
namespace Carrier
open MeasureTheory Real Finset
open scoped ComplexConjugate

private lemma cross (j k : ℕ) :
    (∫ t in (0:ℝ)..1, (z j t * conj (z k t)).re) = if j = k then 1 else 0 := by
  by_cases hj : j = k
  · subst k
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, z_norm]
  rw [if_neg hj]
  let u : ℤ := j - (k:ℤ)
  have hu : u ≠ 0 := by unfold u; omega
  have hh (t : ℝ) : (z j t * conj (z k t)).re = Real.cos ((u:ℝ)*π*t) := by
    unfold z u
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im]
    push_cast
    rw [sub_mul, sub_mul, Real.cos_sub]
    ring
  simp_rw [hh]
  rw [intervalIntegral.integral_comp_mul_left Real.cos
    (by exact mul_ne_zero (by exact_mod_cast hu) pi_pos.ne' : (u:ℝ)*π ≠ 0)]
  rw [integral_cos, mul_one, mul_zero, sin_int_mul_pi, sin_zero, sub_zero, smul_zero]

private lemma cont (j k : ℕ) : Continuous (fun t => (z j t * conj (z k t)).re) := by
  have hc : Continuous (fun t => conj (z k t)) := Complex.continuous_conj.comp (z_cont _)
  have := z_cont j
  fun_prop

theorem μ_energy {N : ℕ} (hN : 0<N) :
    (∫ t in (0:ℝ)..1, ‖μ N t‖^2) ≤ 1/(N:ℝ) := by
  have he (t : ℝ) :
      ‖μ N t‖^2 = ((N:ℝ)⁻¹)^2 * ∑ j ∈ range N, ∑ k ∈ range N, (z j t * conj (z k t)).re := by
    simp only [μ, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    simp only [← Complex.re_sum, ← mul_sum, ← sum_mul, ← map_sum]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [he]
  have hs (j : ℕ) : Continuous (fun t => ∑ k ∈ range N, (z j t * conj (z k t)).re) :=
    continuous_finset_sum _ (fun k _ => cont _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum
    (f := fun j t => ∑ k ∈ range N, (z j t * conj (z k t)).re)
    (fun j _ => (hs j).intervalIntegrable _ _)]
  have hi (j : ℕ) (hj : j ∈ range N) :
      (∫ t in (0:ℝ)..1, ∑ k ∈ range N, (z j t * conj (z k t)).re) = 1 := by
    rw [intervalIntegral.integral_finset_sum (fun k _ => (cont j k).intervalIntegrable _ _)]
    simp_rw [cross]
    simp [hj]
  rw [sum_congr rfl hi, sum_const, card_range, nsmul_eq_mul, mul_one]
  apply le_of_eq
  field_simp
  ring

end Carrier
end
#print axioms Carrier.μ_energy
