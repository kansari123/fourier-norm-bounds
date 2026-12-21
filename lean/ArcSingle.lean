import CircBasic
import EDampRadial

/-! Control one angular arc. The near part is charged its length, the
far part is compared directly with the half-line majorant Damp.both. -/
open MeasureTheory Set Real
noncomputable section
namespace Circ

theorem cont_arc_conv {H K : ℝ → ℝ} (hH : Continuous H) (hK : Continuous K)
    (I : Set ℝ) (hI : IsCompact I) :
    Continuous (fun x => ∫ y in I, K (x-y)*H y ∂μ) := by
  refine continuous_parametric_integral_of_continuous
    (f := fun x y => K (x-y)*H y) ?_ hI
  unfold Function.uncurry
  fun_prop

namespace Single

lemma both_c {U h : ℝ} (_hU : 0 < U) (hh : 0 < h) :
    Continuous (fun d => Damp.both U d h) := by
  unfold Damp.both Damp.radial
  fun_prop (disch := intro d; positivity)

lemma both_n {U h : ℝ} (hU : 0 < U) (hh : 0 < h) (d : ℝ) :
    0 ≤ Damp.both U d h := mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg _))
      (Damp.radial_nonneg hU hh)


lemma both_i {U h : ℝ} (hU : 0 < U) (hh : 0 < h) :
    Integrable (fun d => Damp.both U d h) := by
  refine ((integrable_inv_one_add_sq.comp_div hh.ne').const_mul
    (U/(h^2 * √h))).mono' (both_c hU hh).aestronglyMeasurable ?_
  filter_upwards with d
  rw [Real.norm_of_nonneg (both_n hU hh d)]
  refine (mul_le_of_le_one_left (Damp.radial_nonneg hU hh) (min_le_left _ _)).trans ?_
  unfold Damp.radial
  refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
  have hp : 0 < h^2 + d^2 := by positivity
  have hp' : 0 < 1 + (d/h)^2 := by positivity
  field_simp
  ring

lemma both_bound {U h : ℝ} (hU : 0 < U) (hh : 0 < h) :
    (∫ x, Damp.both U |x| h ∂μ) ≤ Damp.angular U h := by
  let F := fun x => Damp.both U |x| h
  have hc : Continuous F := (both_c hU hh).comp continuous_abs
  have he : (∫ x in -π..0, F x) = ∫ x in (0:ℝ)..π, F x := by
    have ht := intervalIntegral.integral_comp_neg (a:=0) (b:=π) F
    simpa only [F,abs_neg,neg_zero] using ht.symm
  have hpos : (∫ x in (0:ℝ)..π, F x) ≤ Damp.angular U h := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    have ht : (∫ x in Ioc (0:ℝ) π, F x) = ∫ x in Ioc (0:ℝ) π, Damp.both U x h := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro x hx
      unfold F
      rw [abs_of_nonneg hx.1.le]
    rw [ht]
    exact setIntegral_mono_set (both_i hU hh).integrableOn
      (Filter.Eventually.of_forall (both_n hU hh))
      ((show Ioc (0:ℝ) π ⊆ Ioi 0 from fun _ hx => hx.1).eventuallyLE)
  change (∫ x, F x ∂μ) ≤ _
  rw [int_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π), he,
    one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith [Damp.angular_nonneg hU hh, Real.pi_gt_three]

lemma near_bound {L : ℝ} (hL : 0 < L) :
    (∫ x, (Icc (-(4*L)) (4*L)).indicator (fun _ => (1:ℝ)) x ∂μ) ≤ 8*L := by
  rw [integral_indicator measurableSet_Icc, μ, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  have ht : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-(4*L)) (4*L)) volume :=
    continuous_const.integrableOn_Icc
  have hle : (∫ _ : ℝ in Icc (-(4*L)) (4*L), (1:ℝ) ∂volume.restrict (Ioc (-π) π)) ≤
      ∫ _ : ℝ in Icc (-(4*L)) (4*L), (1:ℝ) := by
    refine integral_mono_measure (Measure.restrict_mono (Set.Subset.refl _) Measure.restrict_le_self)
      (Filter.Eventually.of_forall (fun _ => zero_le_one)) ht
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1/(2*π))).trans ?_
  rw [setIntegral_const,smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith),
    one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three]


lemma clip_convolution {H K : ℝ → ℝ} (hH : Continuous H) (hK : Continuous K)
    (hH0 : ∀ x, 0 ≤ H x) {c L U h : ℝ} (hh : 0 < h)
    (hm : (∫ y in Icc (c-L) (c+L), H y ∂μ) ≤ U)
    (hker : ∀ w v : ℝ, |w| ≤ π → |v| ≤ |w|/4 → K (w+v) ≤ 512*h/(h^2+w^2))
    {t : ℝ} (ht : |t| ≤ π) (ht' : 4*L ≤ |t|) :
    min 1 (∫ y in Icc (c-L) (c+L), K (t+c-y)*H y ∂μ) ≤
      512 * min 1 (h*U/(h^2+|t|^2)) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 512),sq_abs]
  refine le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans ?_)
  calc
    _ ≤ ∫ y in Icc (c-L) (c+L), (512*h/(h^2+t^2))*H y ∂μ := by
      refine setIntegral_mono_on (int_cont (by fun_prop)).integrableOn
        (int_cont (by fun_prop)).integrableOn measurableSet_Icc ?_
      intro y hy
      rw [add_sub_assoc]
      exact mul_le_mul_of_nonneg_right
        (hker t (c-y) ht (abs_le.mpr (by constructor <;> linarith [hy.1,hy.2]))) (hH0 y)
    _ ≤ 512*h/(h^2+t^2)*U := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

lemma clip_decay {d a U : ℝ} (hd : 0 ≤ d) (hU : 0 < U) (ha : a ≤ 1)
    (ha' : a ≤ 5*d/U) : a ≤ 5 * min 1 (√(d/U)) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 5)]
  refine le_min (by linarith) ?_
  by_cases he : d/U ≤ 1
  · have hp : 0 ≤ d/U := by positivity
    have he' : d/U ≤ √(d/U) := (Real.le_sqrt hp hp).mpr (by nlinarith)
    rw [mul_div_assoc] at ha'
    linarith
  · linarith [Real.one_le_sqrt.mpr (le_of_not_ge he)]


lemma pointwise {H K G : ℝ → ℝ} (hH : Continuous H) (hK : Continuous K)
    (hH0 : ∀ x, 0 ≤ H x) (hK0 : ∀ x, 0 ≤ K x) (hG0 : ∀ x, 0 ≤ G x)
    {c L U h : ℝ} (hU : 0 < U) (hh : 0 < h)
    (hm : (∫ y in Icc (c-L) (c+L), H y ∂μ) ≤ U)
    (hker : ∀ w v : ℝ, |w| ≤ π → |v| ≤ |w|/4 → K (w+v) ≤ 512*h/(h^2+w^2))
    (hdec : ∀ x, Real.exp (-G x) ≤ (|x-c|+16*L)/U) {t : ℝ} (ht : |t| ≤ π) :
    Real.exp (-G (t+c))*min 1 (∫ y in Icc (c-L) (c+L), K (t+c-y)*H y ∂μ) ≤
      (Icc (-(4*L)) (4*L)).indicator (fun _ => (1:ℝ)) t +
      (2560*h*√h) * Damp.both U |t| h := by
  have h₁ : Real.exp (-G (t+c)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hG0 _))
  have hp : 0 ≤ min 1 (∫ y in Icc (c-L) (c+L), K (t+c-y)*H y ∂μ) := by
    refine le_min zero_le_one (integral_nonneg fun y => ?_)
    exact mul_nonneg (hK0 _) (hH0 _)
  by_cases hd : |t| ≤ 4*L
  · rw [Set.indicator_of_mem (show t ∈ Icc (-(4*L)) (4*L) from abs_le.mp hd)]
    exact (mul_le_of_le_one_left hp h₁).trans ((min_le_left _ _).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (both_n hU hh _))))
  rw [Set.indicator_of_not_mem (show t ∉ Icc (-(4*L)) (4*L) from fun ht' => hd (abs_le.mpr ht')),
    zero_add]
  have h₂ : Real.exp (-G (t+c)) ≤ 5*|t|/U := by
    refine (hdec _).trans (div_le_div_of_nonneg_right ?_ hU.le)
    rw [add_sub_cancel_right]
    linarith
  refine (mul_le_mul (clip_decay (abs_nonneg _) hU h₁ h₂)
    (clip_convolution hH hK hH0 hh hm hker ht (le_of_not_ge hd))
    hp (by exact mul_nonneg (by norm_num) (le_min zero_le_one (Real.sqrt_nonneg _)))).trans_eq ?_
  unfold Damp.both Damp.radial
  have ht0 : √h ≠ 0 := by positivity
  field_simp
  ring

end Single


theorem arc_single {H K G : ℝ → ℝ} (hH : Continuous H) (hK : Continuous K)
    (hG : Continuous G) (hH0 : ∀ x, 0 ≤ H x) (hK0 : ∀ x, 0 ≤ K x) (hG0 : ∀ x, 0 ≤ G x)
    (hKp : Function.Periodic K (2*π)) (hGp : Function.Periodic G (2*π))
    {c L U h : ℝ} (hL : 0 < L) (hU : 0 < U) (hh : 0 < h)
    (hm : (∫ y in Icc (c-L) (c+L), H y ∂μ) ≤ U)
    (hker : ∀ w v : ℝ, |w| ≤ π → |v| ≤ |w|/4 → K (w+v) ≤ 512*h/(h^2+w^2))
    (hdec : ∀ x, Real.exp (-G x) ≤ (|x-c|+16*L)/U) :
    (∫ x, Real.exp (-G x)*min 1 (∫ y in Icc (c-L) (c+L), K (x-y)*H y ∂μ) ∂μ) ≤
      1000000*L + 1000000*h*√h*Damp.angular U h := by
  let F := fun x => Real.exp (-G x)*min 1 (∫ y in Icc (c-L) (c+L), K (x-y)*H y ∂μ)
  have hc : Continuous F := (Real.continuous_exp.comp hG.neg).mul
    (continuous_const.min (cont_arc_conv hH hK _ isCompact_Icc))
  have hp : Function.Periodic F (2*π) := by
    intro x
    have he (y : ℝ) : K (x+2*π-y) = K (x-y) := by
      rw [show x+2*π-y = x-y+2*π by ring,hKp _]
    simp only [F,he,hGp x]
  let A := (Icc (-(4*L)) (4*L)).indicator (fun _ => (1:ℝ))
  let B := fun t => Damp.both U |t| h
  have iA : Integrable A μ := (integrable_const _).indicator measurableSet_Icc
  have iB : Integrable B μ := int_cont ((Single.both_c hU hh).comp continuous_abs)
  have iF : Integrable (fun t => F (t+c)) μ := int_cont (by fun_prop)
  change (∫ x, F x ∂μ) ≤ _
  rw [← int_shift F hp c]
  calc
    _ ≤ ∫ t, A t + (2560*h*√h) * B t ∂μ := by
      refine integral_mono_ae iF (iA.add (iB.const_mul _)) ?_
      filter_upwards [Circ.ae] with t ht
      exact Single.pointwise hH hK hH0 hK0 hG0 hU hh hm hker hdec (abs_le.mpr ht)
    _ ≤ 8*L + (2560*h*√h) * Damp.angular U h := by
      rw [integral_add iA (iB.const_mul _),integral_const_mul]
      exact add_le_add (Single.near_bound hL)
        (mul_le_mul_of_nonneg_left (Single.both_bound hU hh) (by positivity))
    _ ≤ _ := by
      have hn := Damp.angular_nonneg hU hh
      linarith [show 0 ≤ h*√h*Damp.angular U h by positivity]

end Circ
end
#print axioms Circ.arc_single

