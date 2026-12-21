import CircBasic
open Real MeasureTheory Set Finset Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Circ
lemma int_ccont {f : ℝ → ℂ} (hf : Continuous f) : Integrable f μ := by
  exact (hf.integrableOn_Icc (a := -π) (b := π) |>.mono_set Ioc_subset_Icc_self).smul_measure
    ENNReal.ofReal_ne_top

lemma int_cshift (f : ℝ → ℂ) (hf : Function.Periodic f (2*π)) (a : ℝ) :
    (∫ x, f (x+a) ∂μ) = ∫ x, f x ∂μ := by
  unfold μ
  simp only [integral_smul_measure]
  congr 1
  rw [← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    intervalIntegral.integral_comp_add_right]
  simpa only [show -π+a+2*π = π+a by ring,show -π+2*π = π by ring] using
    hf.intervalIntegral_add_eq (-π+a) (-π)

lemma pow_zero_int {n : ℕ} (hn : 0 < n) : (∫ x, (e x)^n ∂μ) = 0 := by
  have hp : e (π / n) ^ n = -1 := by
    unfold e
    rw [← Complex.exp_nat_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),
      Complex.exp_pi_mul_I]
  have eq := int_cshift (fun x => (e x)^n) (fun x => by simp only [e_per x]) (π/n)
  simp_rw [e_add, mul_pow, hp, mul_neg_one, integral_neg] at eq
  linear_combination -eq/2

lemma orth (j k : ℕ) :
    (∫ x, e x ^ j * conj (e x ^ k) ∂μ) = if j = k then 1 else 0 := by
  have unit (x : ℝ) (n : ℕ) : e x ^ n * conj (e x ^ n) = 1 := by
    rw [Complex.mul_conj', norm_pow, norm_e]; simp
  rcases lt_trichotomy j k with hj|hj|hj
  · obtain ⟨l,he⟩ := Nat.exists_eq_add_of_lt hj
    rw [if_neg hj.ne]
    rw [add_assoc] at he
    simp_rw [he, pow_add _ _ (l+1), map_mul, ← mul_assoc, unit, one_mul]
    rw [integral_conj, pow_zero_int (by omega : 0 < l+1), map_zero]
  · subst k; simp_rw [unit]; simp
  · obtain ⟨l,he⟩ := Nat.exists_eq_add_of_lt hj
    rw [if_neg hj.ne']
    rw [add_assoc] at he
    simp_rw [he, pow_add _ _ (l+1), mul_right_comm (e _ ^ k) (e _ ^ (l+1)), unit, one_mul]
    exact pow_zero_int (by omega)

theorem parseval (Q : ℂ[X]) {n : ℕ} (hn : Q.natDegree < n) (r : ℝ) :
    (∫ x, ‖Q.eval ((r:ℂ) * e x)‖^2 ∂μ) = ∑ k ∈ Finset.range n, ‖Q.coeff k‖^2 * (r^k)^2 := by
  let a (k : ℕ) := Q.coeff k * (r:ℂ)^k
  let d (j k : ℕ) (x : ℝ) := a j * conj (a k) * (e x^j * conj (e x^k))
  have he (x : ℝ) : (↑(‖Q.eval ((r:ℂ) * e x)‖^2):ℂ) = ∑ j ∈ range n, ∑ k ∈ range n, d j k x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', eval_eq_sum_range' hn, map_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [d,a,mul_pow,map_mul]; ring
  have hd (j k : ℕ) : Integrable (d j k) μ := int_ccont (continuous_const.mul ((e_cont.pow j).mul (Complex.continuous_conj.comp (e_cont.pow k))))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => hd j k))]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_finset_sum _ (fun k _ => hd j k)]
  unfold d
  simp_rw [integral_const_mul, orth, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq _ _ _, if_pos hj, Complex.mul_conj']
  simp only [a, norm_mul, norm_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    ← abs_pow, sq_abs, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [← Complex.ofReal_pow |r ^ j|, sq_abs, Complex.ofReal_pow, Complex.ofReal_pow]
end Circ
end
