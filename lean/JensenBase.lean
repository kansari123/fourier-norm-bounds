import CircBasic

/-! Normalized angular convolution and its elementary algebra. -/
open Real MeasureTheory Set
noncomputable section
namespace Circ

def T (K f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, K (x-y) * f y ∂μ

@[fun_prop] lemma T_cont {K f : ℝ → ℝ} (hK : Continuous K) (hf : Continuous f) :
    Continuous (T K f) := by
  unfold T
  simp_rw [int_eq]
  refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => K (x-y) * f y) ?_ (-π) π)
  unfold Function.uncurry
  fun_prop

lemma T_cont_param {K : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hK : Continuous K) (hf : Continuous f.uncurry) :
    Continuous (fun x => T K (f x) x) := by
  unfold T
  simp_rw [int_eq]
  refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => K (x-y) * f x y) ?_ (-π) π)
  exact (hK.comp (continuous_fst.sub continuous_snd)).mul hf

lemma T_nonneg {K f : ℝ → ℝ} (hK : ∀ y, 0 ≤ K y) (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ T K f x := integral_nonneg (fun _ => mul_nonneg (hK _) (hf _))

lemma T_mono {K f g : ℝ → ℝ} (hK : Continuous K) (hn : ∀ y, 0 ≤ K y)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ y, f y ≤ g y) (x : ℝ) :
    T K f x ≤ T K g x := by
  exact integral_mono (int_cont (by fun_prop)) (int_cont (by fun_prop))
    (fun y => mul_le_mul_of_nonneg_left (h y) (hn _))

lemma T_const {K : ℝ → ℝ} (hK : ∀ x, (∫ y, K (x-y) ∂μ) = 1) (a x : ℝ) :
    T K (fun _ => a) x = a := by
  rw [T, integral_mul_const, hK x, one_mul]

lemma T_mul {K f : ℝ → ℝ} (a x : ℝ) :
    T K (fun y => a * f y) x = a * T K f x := by
  unfold T
  simp_rw [mul_left_comm _ a]
  rw [integral_const_mul]

lemma T_add {K f g : ℝ → ℝ} (hK : Continuous K) (hf : Continuous f)
    (hg : Continuous g) (x : ℝ) : T K (fun y => f y + g y) x = T K f x + T K g x := by
  unfold T
  simp_rw [mul_add]
  exact integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop))

lemma T_sub {K f g : ℝ → ℝ} (hK : Continuous K) (hf : Continuous f)
    (hg : Continuous g) (x : ℝ) : T K (fun y => f y - g y) x = T K f x - T K g x := by
  unfold T
  simp_rw [mul_sub]
  exact integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop))

end Circ
end
