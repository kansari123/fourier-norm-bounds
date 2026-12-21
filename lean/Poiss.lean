import CircDef

/-!
Poisson representation for the log modulus of a polynomial without
any zeros in the closed unit disk. We deduce the representation from
the disk Cauchy integral formula by applying it to
z ↦ (1 - |w|²) f(z) / (1 - conj(w) z). We construct a holomorphic
logarithm of each linear factor up to an imaginary additive constant.
No limiting argument at boundary zeros is included here.
-/

open scoped ComplexConjugate
open Metric Real MeasureTheory Polynomial
noncomputable section
namespace Circ

private def kernel (w z : ℂ) : ℝ := (1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2

private lemma circ_mem (y : ℝ) : circleMap 0 1 y ∈ closedBall (0 : ℂ) 1 :=
  sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one y)

private lemma nz_aux {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj w * z ≠ 0 := by
  have hlt : ‖conj w * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz) hw
  exact sub_ne_zero.mpr (fun he => by rw [← he, norm_one] at hlt; exact lt_irrefl _ hlt)

private lemma kernel_aux {w z : ℂ} (hz : ‖z‖ = 1) (a : ℂ) :
    z * Complex.I * ((z - w)⁻¹ *
      (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * a / (1 - conj w * z))) =
    Complex.I * ((kernel w z : ℂ) * a) := by
  have hzz : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hz]
    simp
  have hd : ((‖z - w‖ ^ 2 : ℝ) : ℂ) = conj (z - w) * (z - w) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have h1 : 1 - conj w * z = conj (z - w) * z := by
    rw [map_sub, sub_mul, hzz]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [kernel, Complex.ofReal_div, hd, h1]
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (Complex.I * (z - w)⁻¹ * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * a *
    (conj (z - w))⁻¹) * mul_inv_cancel₀ hz0

private lemma kernel_complex {w : ℂ} (hw : ‖w‖ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1)) :
    (∫ y in (0 : ℝ)..2 * π, (kernel w (circleMap 0 1 y) : ℂ) * f (circleMap 0 1 y)) =
      ((2 * π : ℝ) : ℂ) * f w := by
  let g (z : ℂ) := ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * f z / (1 - conj w * z)
  have hg : DifferentiableOn ℂ g (closedBall 0 1) := by
    refine ((differentiableOn_const _).mul hf).div (by fun_prop) ?_
    intro z hz
    exact nz_aux hw (by simpa only [mem_closedBall, dist_zero_right] using hz)
  have gw : g w = f w := by
    have hk := nz_aux hw hw.le
    unfold g
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self, mul_comm, mul_div_cancel_right₀ _ hk]
  have hc := hg.circleIntegral_sub_inv_smul
    (show w ∈ ball (0 : ℂ) 1 from by simpa [mem_ball] using hw)
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul, gw] at hc
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ y in (0 : ℝ)..2 * π, circleMap 0 1 y * Complex.I *
          ((circleMap 0 1 y - w)⁻¹ * g (circleMap 0 1 y)) := by
      apply intervalIntegral.integral_congr
      intro y _
      exact (kernel_aux (w := w) (by simp [norm_circleMap_zero] : ‖circleMap 0 1 y‖ = 1)
        (f (circleMap 0 1 y))).symm
    _ = _ := by rw [hc]; push_cast; ring

private lemma kernel_real {w : ℂ} (hw : ‖w‖ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1)) :
    (f w).re = ∫ y, kernel w (circleMap 0 1 y) * (f (circleMap 0 1 y)).re ∂μ := by
  have hz (y : ℝ) : ‖circleMap 0 1 y - w‖ ^ 2 ≠ 0 := by
    refine pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => ?_)))
    rw [← h, norm_circleMap_zero, abs_one] at hw
    exact lt_irrefl _ hw
  have hk : Continuous (fun y => kernel w (circleMap 0 1 y)) :=
    continuous_const.div (((continuous_circleMap 0 1).sub continuous_const).norm.pow 2) hz
  have hi := ((Complex.continuous_ofReal.comp hk).mul
    (hf.continuousOn.comp_continuous (continuous_circleMap 0 1) circ_mem)).intervalIntegrable (μ := volume)
      (0 : ℝ) (2 * π)
  have he := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) hi
  simp only [Function.comp_apply, kernel_complex hw hf, Complex.reCLM_apply,
    Complex.re_ofReal_mul] at he
  have hp : Function.Periodic (fun y => kernel w (circleMap 0 1 y) *
      (f (circleMap 0 1 y)).re) (2 * π) := by
    intro y
    simp only [periodic_circleMap 0 1 y]
  have hs := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add, he] at hs
  rw [μ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]), hs]
  field_simp

private lemma norm_e_aux (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

private lemma e_eq_circle (x : ℝ) : e x = circleMap 0 1 x := by
  simp [circleMap_zero,e]

private lemma kernel_eq {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    kernel ((r : ℂ) * e x) (e y) = P r (x-y) := by
  have hn : e y ≠ 0 := Complex.exp_ne_zero _
  have he : e (x-y) = e x / e y := by
    rw [e, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    rfl
  unfold P kernel
  rw [he, ← mul_div_assoc, one_sub_div hn, norm_div, norm_e_aux, div_one,
    norm_mul, norm_e_aux, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

lemma re_poisson {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 1))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    (f ((r : ℂ) * e x)).re = ∫ y, P r (x-y) * (f (e y)).re ∂μ := by
  have hw : ‖(r : ℂ) * e x‖ < 1 := by
    rw [norm_mul, norm_e_aux, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact hr'
  simpa only [← e_eq_circle, kernel_eq hr] using kernel_real hw hf

lemma P_int {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    (∫ y, P r (x-y) ∂μ) = 1 := by
  simpa using (re_poisson (differentiableOn_const (1 : ℂ)) hr hr' x).symm

/-- Real part of a holomorphic function giving log |z - a| when |a| > 1. -/
private lemma linear_log (a : ℂ) (ha : 1 < ‖a‖) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → (f z).re = Real.log ‖z - a‖ := by
  have ha0 := lt_trans zero_lt_one ha
  have hn := norm_ne_zero_iff.mp ha0.ne'
  have slit {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 - z / a ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (.inl ?_)
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    apply lt_of_le_of_lt (Complex.re_le_norm _)
    rw [norm_div, div_lt_iff₀ ha0, one_mul]
    exact hz.trans_lt ha
  refine ⟨fun z => Complex.log (1 - z / a) + Complex.log a, ?_, ?_⟩
  · refine DifferentiableOn.add (DifferentiableOn.clog (by fun_prop) ?_) (differentiableOn_const _)
    exact fun z hz => slit (by simpa only [mem_closedBall,dist_zero_right] using hz)
  · intro z hz
    rw [Complex.add_re, Complex.log_re, Complex.log_re,
      ← Real.log_mul (norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (slit hz))) ha0.ne',
      ← norm_mul, one_sub_div hn, div_mul_cancel₀ _ hn, norm_sub_rev]

private lemma product_log (c : ℂ) (S : Multiset ℂ)
    (hs : ∀ z : ℂ, ‖z‖ ≤ 1 → c * (S.map (fun a => z - a)).prod ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → (f z).re = Real.log ‖c * (S.map (fun a => z - a)).prod‖ := by
  induction S using Multiset.induction_on with
  | empty =>
    exact ⟨fun _ => Complex.log c, differentiableOn_const _, fun z _ => by simp [Complex.log_re]⟩
  | @cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_left_comm c] at hs ⊢
    have ha : 1 < ‖a‖ := by
      by_contra! hn
      exact hs a hn (by simp)
    have ht (z : ℂ) (hz : ‖z‖ ≤ 1) : c * (S.map (fun b => z - b)).prod ≠ 0 :=
      right_ne_zero_of_mul (hs z hz)
    obtain ⟨g, hg, hrg⟩ := ih ht
    obtain ⟨f, hf, hrf⟩ := linear_log a ha
    refine ⟨fun z => f z + g z, hf.add hg, ?_⟩
    intro z hz
    rw [Complex.add_re, hrf z hz, hrg z hz, norm_mul (z - a),
      Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul (hs z hz)))
        (norm_ne_zero_iff.mpr (ht z hz))]

theorem log_poisson (A : ℂ[X]) (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → A.eval z ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    Real.log ‖A.eval ((r:ℂ) * e x)‖ = ∫ y, P r (x-y) * Real.log ‖A.eval (e y)‖ ∂μ := by
  have hfac := Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits A)
  simp only [hfac] at hz
  obtain ⟨f, hf, hrf⟩ := product_log A.leadingCoeff A.roots hz
  have hw : ‖(r : ℂ) * e x‖ ≤ 1 := by
    rw [norm_mul, norm_e_aux, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact hr'.le
  have h := re_poisson hf hr hr' x
  have hy (y : ℝ) := hrf (e y) (norm_e_aux y).le
  simpa only [hrf _ hw, hy, ← hfac] using h

end Circ
end
#print axioms Circ.log_poisson
#print axioms Circ.P_int
