import TrError
import JensenBase
import FejerKernel
open Real MeasureTheory Set Finset
noncomputable section
namespace Circ
lemma chord_upper (t:ℝ) : ‖1 - e t‖ ≤ |t| := by
  rw [norm_sub_rev]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,norm_e]
  simp only [Complex.normSq_one, map_one, mul_one, e, Complex.exp_ofReal_mul_I_re, sq_abs]
  have hu := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t/2)) 2
  rw [sq_abs,sq_abs,Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
  linarith

lemma e_lip (x y:ℝ) : ‖e x - e y‖ ≤ |x-y| := by
  have h : e x - e y = (e (x-y)-1)*e y := by
    rw [sub_mul,← e_add,sub_add_cancel,one_mul]
  rw [h,norm_mul,norm_e,mul_one,norm_sub_rev]
  exact chord_upper _

lemma rad_pos {r:ℝ} (hr : 0 ≤ r) (_hr' : r < 1) (t : ℝ) :
    1-r ≤ ‖1-(r:ℂ)*e t‖ := by
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using
    norm_sub_norm_le (1:ℂ) ((r:ℂ)*e t)

lemma P_cont {r:ℝ} (hr:0≤r) (hr':r<1) : Continuous (P r) := by
  exact continuous_const.div (by fun_prop) (fun t => ne_of_gt (pow_pos
    (lt_of_lt_of_le (sub_pos.mpr hr') (rad_pos hr hr' t)) _))

lemma P_nonneg {r:ℝ} (hr:0≤r) (hr':r<1) (t:ℝ) : 0 ≤ P r t :=
  div_nonneg (by nlinarith) (sq_nonneg _)
lemma P_per (r:ℝ) : Function.Periodic (P r) (2*π) := by
  intro x; simp only [P, e_per x]

lemma T_mean {K f : ℝ→ℝ} (hk : Continuous K) (hp : Function.Periodic K (2*π))
    (hu : ∀ x, (∫ y, K (x-y) ∂μ)=1) (hf : Continuous f) :
    (∫ x, T K f x ∂μ) = ∫ x, f x ∂μ := by
  have unit : (∫ x, K x ∂μ) = 1 := (int_sub K hp 0).symm.trans (hu 0)
  unfold T
  rw [swap_c (fun x t => K (x-t)*f t) (by unfold Function.uncurry; fun_prop)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    dsimp only; rw [integral_mul_const, show (∫ x, K (x-y) ∂μ) = 1 from
      (int_shift K hp (-y)).trans unit, one_mul])
end Circ
end
