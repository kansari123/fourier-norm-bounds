import TrErrorBase
import CircBasic
open Real MeasureTheory Set Finset
noncomputable section
namespace Circ

/-! Normalized angular integration of an even function. -/
lemma even_int {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ x, f (-x) = f x) :
    (∫ x, f x ∂μ) = (1/π) * ∫ x in Ioc (0:ℝ) π, f x := by
  rw [int_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π)]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := π) f
  simp only [hf,neg_zero] at h
  rw [← h, intervalIntegral.integral_of_le pi_pos.le]
  ring

lemma even_int_le {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ x, f (-x) = f x)
    (hn : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ≤ ∫ x in Ioc (0:ℝ) π, f x := by
  rw [even_int hc hf]
  exact mul_le_of_le_one_left (integral_nonneg hn)
    ((div_le_one pi_pos).mpr (by linarith [pi_gt_three]))

lemma swap_c (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    (∫ x, ∫ t, f x t ∂μ ∂μ) = ∫ t, ∫ x, f x t ∂μ ∂μ := by
  have h : -π ≤ π := by linarith [pi_pos]
  simp_rw [int_eq, intervalIntegral.integral_of_le h, integral_const_mul]
  congr 2
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma int_paramC {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ t, f x t ∂μ) := by
  simp_rw [int_eq]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _)

def err (K g : ℝ → ℝ) := ∫ x, ∫ y, K (x-y) * (g y-g x)^2 ∂μ ∂μ

def Etrans (g : ℝ → ℝ) (t : ℝ) := ∫ x, (g (x+t) - g x)^2 ∂μ

lemma Etrans_nn (g : ℝ → ℝ) (t : ℝ) : 0 ≤ Etrans g t := integral_nonneg fun _ => sq_nonneg _

lemma Etrans_C {g : ℝ → ℝ} (hg : Continuous g) : Continuous (Etrans g) := by
  apply int_paramC (f := fun t x => (g (x+t)-g x)^2)
  unfold Function.uncurry
  fun_prop

lemma Etrans_even {g : ℝ → ℝ} (hp : Function.Periodic g (2*π)) (t : ℝ) :
    Etrans g (-t) = Etrans g t := by
  let f := fun x => (g (x+-t)-g x)^2
  have hf : Function.Periodic f (2*π) := by
    intro x
    unfold f
    rw [show x+2*π+-t=x+-t+2*π by ring,hp (x+-t), hp x]
  unfold Etrans
  rw [← int_shift f hf t]
  simp [f, sub_sq_comm]

lemma err_eq {K g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g (2*π))
    (hk : Continuous K) (hkp : Function.Periodic K (2*π)) :
    err K g = ∫ t, K (-t) * Etrans g t ∂μ := by
  let F := fun x t => K (-t)*(g (x+t)-g x)^2
  have he (x : ℝ) : (∫ y, K (x-y) * (g y-g x)^2 ∂μ) = ∫ t, F x t ∂μ := by
    let f := fun y => K (x-y) * (g y-g x)^2
    have hf : Function.Periodic f (2*π) := by
      intro y
      unfold f
      rw [show x-(y+2*π)=x-y-2*π by ring,hkp.sub_eq, hp y]
    rw [← int_shift f hf x]
    simp [F,f,add_comm]
  unfold err
  simp_rw [he]
  rw [swap_c F (by unfold F Function.uncurry; fun_prop)]
  simp only [F,Etrans,integral_const_mul]

def kern (C h t : ℝ) := C*h/(h^2+t^2)

lemma kern_C {h : ℝ} (hh : 0 < h) (C : ℝ) : Continuous (kern C h) :=
    continuous_const.div (by fun_prop) (fun t => by positivity)

lemma err_reduce {K g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g (2*π))
    (hk : Continuous K) (hkp : Function.Periodic K (2*π)) {C h : ℝ}
    (hC : 0 ≤ C) (hh : 0 < h)
    (hK : ∀ t ∈ Icc (-π) π, K t ≤ C*h/(h^2+t^2)) :
    err K g ≤ ∫ t in Ioc (0:ℝ) π, kern C h t * Etrans g t := by
  rw [err_eq hg hp hk hkp]
  have hi := (kern_C hh C).mul (Etrans_C hg)
  refine le_trans ?_ (even_int_le hi ?_ ?_)
  · apply integral_mono_ae (int_cont ((hk.comp continuous_neg).mul (Etrans_C hg))) (int_cont hi)
    filter_upwards [Circ.ae] with t ht
    apply mul_le_mul_of_nonneg_right _ (Etrans_nn _ _)
    simpa [kern] using hK (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  · intro t
    simp [Etrans_even hp,kern]
  · intro t
    exact mul_nonneg (by unfold kern; positivity) (Etrans_nn _ _)

end Circ
end
