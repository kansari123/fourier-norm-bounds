import CircDef
open Real MeasureTheory Set
noncomputable section
namespace Circ
@[simp] lemma norm_e (x:ℝ) : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by simp [e, add_mul, Complex.exp_add]
lemma e_sub (x y : ℝ) : e (x-y) = e x * star (e y) := by
  simp [e, add_mul, sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.star_def, ← Complex.exp_conj]
lemma e_per : Function.Periodic e (2*π) := by
  intro x
  rw [e_add]
  simp [e, Complex.exp_two_pi_mul_I]
@[fun_prop] lemma e_cont : Continuous e := by unfold e; fun_prop

instance : IsProbabilityMeasure μ := by
  constructor
  simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [← ENNReal.ofReal_mul (by positivity), show π - -π = 2*π by ring,
    one_div, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma ae : ∀ᵐ x ∂μ, x ∈ Icc (-π) π := by
  apply Measure.ae_smul_measure
  exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h

lemma int_cont {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  exact (hf.integrableOn_Icc (a := -π) (b := π) |>.mono_set Ioc_subset_Icc_self).smul_measure
    ENNReal.ofReal_ne_top

lemma int_eq (f : ℝ → ℝ) :
    (∫ x, f x ∂μ) = (1/(2*π)) * ∫ x in -π..π, f x := by
  rw [μ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]

lemma int_shift (f : ℝ → ℝ) (hf : Function.Periodic f (2*π)) (a : ℝ) :
    (∫ x, f (x+a) ∂μ) = ∫ x, f x ∂μ := by
  rw [int_eq, int_eq f, intervalIntegral.integral_comp_add_right]
  congr 1
  simpa only [show -π+a+2*π = π+a by ring,show -π+2*π = π by ring] using
    hf.intervalIntegral_add_eq (-π+a) (-π)

lemma int_sub (f : ℝ → ℝ) (hf : Function.Periodic f (2*π)) (a : ℝ) :
    (∫ x, f (a-x) ∂μ) = ∫ x, f x ∂μ := by
  rw [int_eq, int_eq f, intervalIntegral.integral_comp_sub_left]
  congr 1
  simpa only [show a-π+2*π = a- -π by ring,show -π+2*π = π by ring] using
    hf.intervalIntegral_add_eq (a-π) (-π)
end Circ
end
