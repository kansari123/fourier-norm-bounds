import EMultiBase

/-! The fourth moment argument uses independent high-frequency limits
rather than random carriers. With Φ(x,W)=x²+6 x W +3W², any new packet g
can be charged to W with cost |g|². The slack is 2|g|⁴. -/
noncomputable section
namespace EMulti
open MeasureTheory Polynomial Filter Topology
open scoped ComplexConjugate

theorem polyCont (P : ℝ[X]) : Continuous (fun t => P.eval t) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

theorem waveCont {n : ℕ} {f : ℝ → ℂ} (hf : Wave n f) : Continuous f := by
  obtain ⟨a,w,_,h⟩ := hf
  rw [show f = _ from funext h]
  fun_prop

theorem oscZero (g : ℝ → ℂ) (hg : Continuous g) :
    Tendsto (fun u => ∫ t in (0:ℝ)..1, (Rot u t * g t).re) atTop (𝓝 0) := by
  have h := Real.tendsto_integral_exp_smul_cocompact
    ((Set.Ioc (0:ℝ) 1).indicator g)
  have h' := h.mono_left (show (atTop : Filter ℝ) ≤ cocompact ℝ by
    rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
  have hl := (Complex.continuous_re.tendsto 0).comp h'
  refine hl.congr ?_
  intro u
  rw [Function.comp_apply, intervalIntegral.integral_of_le zero_le_one]
  have hg' : Continuous (fun t => Rot u t * g t) := by unfold Rot; fun_prop
  have he (t : ℝ) :
      Real.fourierChar (-(t*u)) • (Set.Ioc (0:ℝ) 1).indicator g t =
        (Set.Ioc (0:ℝ) 1).indicator (fun y => Rot u y * g y) t := by
    by_cases ht : t ∈ Set.Ioc (0:ℝ) 1 <;>
      simp [Set.indicator, ht, Circle.smul_def, Real.fourierChar_apply, Rot]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc]
  exact (integral_re (f:=fun t => Rot u t * g t)
    (μ:=volume.restrict (Set.Ioc (0:ℝ) 1)) hg'.integrableOn_Ioc).symm

def mixed (a : ℂ) (b W : ℝ) : ℂ :=
  (b:ℂ) * conj a * ((4*(‖a‖^2 + b^2) + 12*W:ℝ):ℂ)

theorem potStep (a z : ℂ) (b W : ℝ) (hz : ‖z‖ = 1) :
    Pot (‖a + z * (b:ℂ)‖^2) W ≤
      Pot (‖a‖^2) (W+b^2) + (z * mixed a b W).re := by
  let u := z * (b:ℂ) * conj a
  have hn : ‖a + z * (b:ℂ)‖^2 = ‖a‖^2 + b^2 + 2*u.re := by
    rw [add_comm a, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, hz, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, add_comm (b^2)]
  have hmix : (z * mixed a b W).re = u.re * (4*(‖a‖^2+b^2)+12*W) := by
    rw [mixed, ← mul_assoc, ← mul_assoc]
    simp only [u, Complex.mul_re _ (↑(_ : ℝ)), Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hu : u.re^2 ≤ b^2*‖a‖^2 := by
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm u) 2).trans
    simp only [u,norm_mul,hz,one_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,le_refl]
  rw [hn,hmix]
  unfold Pot
  nlinarith only [hu, sq_nonneg (b^2)]



theorem packet {C : ℝ} {n : ℕ} {W : ℝ → ℝ} {p : ℝ} (hc : 0 ≤ C) (hw : Continuous W)
    (P : ℝ[X])
    (h : ∀ f, Wave n f → ∀ u : ℝ, ‖f 0 + ↑(p + P.eval 0)‖^4 ≤
        C * ∫ t in (0:ℝ)..1, Pot (‖f t + Rot u t * ↑(P.eval t)‖^2) (W t)) :
    Claim C n (fun t => W t + P.eval t ^ 2) (p + P.eval 0) := by
  intro f hf
  have hfc := waveCont hf
  have hpc := polyCont P
  let g := fun t => mixed (f t) (P.eval t) (W t)
  let H := fun t => Pot (‖f t‖^2) (W t + P.eval t^2)
  have hg : Continuous g := by
    have hstar : Continuous (fun t => conj (f t)) := Complex.continuous_conj.comp hfc
    unfold g mixed
    fun_prop
  have hH : Continuous H := by unfold H Pot; fun_prop
  have ht := (tendsto_const_nhds (x:=C)).mul
    ((tendsto_const_nhds (x:=∫ t in (0:ℝ)..1, H t)).add (oscZero g hg))
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards with u
  specialize h f hf u
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
  have hr : Continuous (fun t => (Rot u t * g t).re) := by unfold Rot; fun_prop
  rw [← intervalIntegral.integral_add (hH.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable
    unfold Pot Rot
    fun_prop
  · exact (hH.add hr).intervalIntegrable _ _
  · intro t _
    exact potStep _ _ _ _ (Complex.norm_exp_ofReal_mul_I _)
end EMulti

