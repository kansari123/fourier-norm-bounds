import TrErrorMass
open Real MeasureTheory Set Finset
noncomputable section
namespace Circ

/-! Kernel estimates for the angular translation energy. Integrating
in the radial variable first recovers exactly the fractional power of
the translation size, with no logarithmic loss. -/

lemma kern_min {C h t : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (ht : 0 < t) :
    kern C h t ≤ C/t * min 1 (h/t) := by
  unfold kern
  rcases le_total h t with he|he
  · rw [min_eq_right ((div_le_one ht).mpr he)]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < t^2)
      (le_add_of_nonneg_left (sq_nonneg h))).trans_eq ?_
    field_simp; left; ring
  · rw [min_eq_left ((one_le_div ht).mpr he),mul_one]
    rw [div_le_div_iff₀ (by positivity) ht]
    exact (show C*h*t = C*(h*t) by ring).le.trans (mul_le_mul_of_nonneg_left
      (by nlinarith) hC)

lemma kern_sqrt {C h t : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (ht : 0 < t) :
    kern C h t ≤ C*√h/(t*√t) := by
  refine (kern_min hC hh ht).trans ?_
  rw [show C*√h/(t*√t) = C/t * (√h/√t) by field_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.sqrt_div hh.le]
  rcases le_total h t with he|he
  · exact (min_le_right _ _).trans (Real.le_sqrt_of_sq_le
      (by nlinarith [(div_le_one ht).mpr he, (show 0 < h/t by positivity)]))
  · exact (min_le_left _ _).trans
      (Real.le_sqrt_of_sq_le (by simpa using (one_le_div ht).mpr he))

lemma kern_t_int {a C t : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (ht : 0 < t) :
    (∫ h in Ioc a 1, kern C h t / (h*√h)) ≤ 4*C/(t*√t) := by
  have hi : IntegrableOn (fun h => C/t * Damp.cap t h) (Ioi 0) :=
    Integrable.const_mul (Damp.cap_int ht).1 _
  have hs : Ioc a 1 ⊆ Ioi (0:ℝ) := fun _ hh => ha.trans hh.1
  refine le_trans ?_ ((setIntegral_mono_set (s := Ioc a 1) hi ?_
    (Filter.Eventually.of_forall fun _ h => hs h)).trans ?_)
  · apply integral_mono_of_nonneg _ (hi.mono_set hs)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with h hh
      have hp : 0 < h := hs hh
      unfold Damp.cap
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (kern_min hC hp ht) (by positivity)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with h hh
      have hp : 0 < h := hs hh
      dsimp [kern]
      positivity
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with h hh
    exact mul_nonneg (by positivity) (Damp.cap_nonneg ht hh)
  · rw [integral_const_mul, (Damp.cap_int ht).2]
    exact le_of_eq (by field_simp; ring)

lemma kern_both {a : ℝ} (ha : 0 < a) (C : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (Function.uncurry fun h t => kern C h t * Etrans g t / (h*√h))
      ((volume.restrict (Ioc a 1)).prod (volume.restrict (Ioc (0:ℝ) π))) := by
  rw [Measure.prod_restrict]
  have hc : ContinuousOn (Function.uncurry fun h t => kern C h t * Etrans g t / (h*√h))
      (Icc a 1 ×ˢ Icc (0:ℝ) π) := by
    unfold Function.uncurry kern
    apply ContinuousOn.div
    · exact (ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp => by
        have : 0 < p.1 := ha.trans_le hp.1.1
        positivity)).mul ((Etrans_C hg).comp continuous_snd).continuousOn
    · fun_prop
    · intro p hp
      have : 0 < p.1 := ha.trans_le hp.1.1
      positivity
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

variable {m : ℕ} [NeZero m] {U c : Fin m → ℝ} {eps : ℝ}

/-- In particular use h = 1/N and the Fejér kernel. -/
theorem G_err_fixed (hU : ∀ i, 0 < U i) (he : 0 < eps)
    (hc : ∀ i, c i ∈ Icc (-π) π) {K : ℝ → ℝ} (hk : Continuous K)
    (hkp : Function.Periodic K (2*π)) {C h : ℝ} (hC : 0 ≤ C) (hh : 0 < h)
    (hK : ∀ t ∈ Icc (-π) π, K t ≤ C*h/(h^2+t^2)) :
    err K (G U c eps) ≤ 6144 * C * √h * ∑ i, √(U i) := by
  have hg := G_cont (c := c) hU he
  refine (err_reduce hg (G_periodic U c eps) hk hkp hC hh hK).trans ?_
  obtain ⟨hi,hb⟩ := G_energy hU he hc
  have hj := Integrable.const_mul hi (C*√h)
  refine (setIntegral_mono_on (((kern_C hh C).mul (Etrans_C hg)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) hj measurableSet_Ioc ?_).trans ?_
  · intro t ht
    refine (mul_le_mul_of_nonneg_right (kern_sqrt hC hh ht.1) (Etrans_nn _ _)).trans_eq ?_
    ring
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*√h)).trans_eq ?_
    ring

/-- The integrated Poisson error. Both the radial cutoff and the
number of scales are arbitrary. -/
theorem G_err_integrated (hU : ∀ i, 0 < U i) (he : 0 < eps)
    (hc : ∀ i, c i ∈ Icc (-π) π) {K : ℝ → ℝ → ℝ} {a C : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C)
    (hk : ∀ h ∈ Ioc a 1, Continuous (K h))
    (hkp : ∀ h ∈ Ioc a 1, Function.Periodic (K h) (2*π))
    (hK : ∀ h ∈ Ioc a 1, ∀ t ∈ Icc (-π) π, K h t ≤ C*h/(h^2+t^2)) :
    (∫ h in Ioc a 1, err (K h) (G U c eps) / (h*√h)) ≤
      24576 * C * ∑ i, √(U i) := by
  have hg := G_cont (c := c) hU he
  have hi := kern_both ha C hg
  by_cases hI : IntegrableOn (fun h => err (K h) (G U c eps) / (h*√h)) (Ioc a 1)
  swap
  · rw [integral_undef hI]
    positivity
  refine (setIntegral_mono_on hI hi.integral_prod_left measurableSet_Ioc ?_).trans ?_
  · intro h hh
    have hh' := ha.trans hh.1
    simp only [Function.uncurry]
    rw [integral_div]
    exact div_le_div_of_nonneg_right (err_reduce hg (G_periodic U c eps)
      (hk h hh) (hkp h hh) hC hh' (hK h hh)) (by positivity)
  simp only [Function.uncurry]
  rw [integral_integral_swap hi]
  obtain ⟨hE,hb⟩ := G_energy hU he hc
  have hj := Integrable.const_mul hE (4*C)
  refine (setIntegral_mono_on hi.swap.integral_prod_left hj measurableSet_Ioc ?_).trans ?_
  · intro t ht
    have hr := mul_le_mul_of_nonneg_right (kern_t_int ha hC ht.1) (Etrans_nn (G U c eps) t)
    rw [← integral_mul_const] at hr
    simp only [Function.comp_apply,Prod.swap_prod_mk,Function.uncurry,mul_div_right_comm]
    exact hr.trans_eq (by ring)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*C)).trans_eq ?_
    ring

#print axioms G_err_fixed
#print axioms G_err_integrated
end Circ
end
