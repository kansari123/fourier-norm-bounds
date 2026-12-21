import TrError
open Real MeasureTheory Set Finset
noncomputable section
namespace Circ

lemma trcap {u eps t : ℝ} (hu : 0 < u) (he : 0 < eps) (ht : 0 < t) :
    Damp.trough u eps t ≤ 2 * u * √u * Damp.cap u t := by
  apply max_le (mul_nonneg (by positivity) (Damp.cap_nonneg hu ht))
  rcases le_total t u with h|h
  · refine (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left hu.le ht (by linarith : t ≤ t+eps))).trans ?_
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < √(u/t))
    rw [Real.log_sqrt (by positivity), Real.sqrt_div hu.le] at hl
    unfold Damp.cap
    rw [min_eq_right ((div_le_one hu).mpr h)]
    have hE : 2 * u * √u * (t/u / (t * √t)) = 2 * (√u/√t) := by field_simp; ring
    rw [hE]
    linarith
  · exact (Real.log_nonpos (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))).trans
      (mul_nonneg (by positivity) (Damp.cap_nonneg hu ht))

lemma arc_mass {u eps : ℝ} (hu : 0 < u) (he : 0 < eps) (c : ℝ) :
    (∫ x, Damp.trough u eps (arc (x-c)) ∂μ) ≤ 8*u := by
  let f (x : ℝ) := Damp.trough u eps (arc x)
  have hc : Continuous f := by
    unfold f Damp.trough
    apply continuous_const.max
    apply Continuous.log
    · exact continuous_const.div (by unfold arc; fun_prop)
        (fun x => (add_pos_of_nonneg_of_pos (arc_nn _) he).ne')
    · intro x
      have := arc_nn x
      positivity
  have hp : Function.Periodic f (2*π) := fun x => by unfold f; rw [arc_per x]
  have ht : ∀ x, f (-x) = f x := by intro x; simp [f,arc]
  simp_rw [sub_eq_add_neg]
  rw [int_shift f hp (-c)]
  refine (even_int_le hc ht (fun _ => Damp.trough_nonneg _ _ _)).trans ?_
  have hi : IntegrableOn (fun t => 2 * u * √u * Damp.cap u t) (Ioi 0) :=
    Integrable.const_mul (Damp.cap_int hu).1 _
  refine le_trans ?_ ((setIntegral_mono_set (s := Ioc (0:ℝ) π) hi ?_
    (Filter.Eventually.of_forall fun _ ht => ht.1)).trans ?_)
  · apply setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    intro t ht
    unfold f
    rw [arc_eq (by rw [abs_of_pos ht.1]; exact ht.2),abs_of_pos ht.1]
    exact trcap hu he ht.1
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (by positivity) (Damp.cap_nonneg hu ht)
  · rw [integral_const_mul, (Damp.cap_int hu).2]
    have hs := Real.sqrt_pos.mpr hu
    rw [← mul_div_assoc, div_le_iff₀ hs]
    exact le_of_eq (by ring)

variable {m : ℕ} [NeZero m] {U c : Fin m → ℝ} {eps : ℝ}

theorem G_int (hU : ∀ i, 0 < U i) (he : 0 < eps) (c : Fin m → ℝ) :
    (∫ x, G U c eps x ∂μ) ≤ 8 * ∑ i, U i := by
  let f (i : Fin m) (x : ℝ) := Damp.trough (U i) eps (arc (x-c i))
  have hi (i : Fin m) (_ : i ∈ Finset.univ) : Integrable (f i) μ := by
    have hu := hU i
    apply int_cont
    unfold f Damp.trough
    apply continuous_const.max
    apply Continuous.log
    · exact continuous_const.div (by unfold arc; fun_prop)
        (fun x => (add_pos_of_nonneg_of_pos (arc_nn _) he).ne')
    · intro x
      have := arc_nn (x-c i)
      positivity
  refine (integral_mono (int_cont (G_cont hU he)) (integrable_finset_sum univ hi) ?_).trans ?_
  · intro x
    exact sup'_le _ _ (fun i hi => single_le_sum
      (f := fun j => f j x) (fun _ _ => Damp.trough_nonneg _ _ _) hi)
  · rw [integral_finset_sum _ hi,Finset.mul_sum]
    exact sum_le_sum fun i _ => arc_mass (hU i) he (c i)

lemma G_Etrans_bound (hU : ∀ i, 0 < U i) (he : 0 < eps)
    (hc : ∀ i, c i ∈ Icc (-π) π) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) π) :
    Etrans (G U c eps) t ≤ ∫ x, Damp.diffSquare (U3 U) (c3 c) eps t x := by
  have hu : ∀ i, 0 < U3 U i := fun i => hU _
  have hi := (Damp.diffSquare_int (c := c3 c) hu he ht.1).1
  have hn (x : ℝ) : 0 ≤ Damp.diffSquare (U3 U) (c3 c) eps t x := sq_nonneg _
  have hl : -π ≤ π := by linarith [pi_pos]
  unfold Etrans
  rw [int_eq, intervalIntegral.integral_of_le hl]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc (-π) π) hi (Filter.Eventually.of_forall hn))
  have hE : EqOn (fun x => (G U c eps (x+t)-G U c eps x)^2)
      (Damp.diffSquare (U3 U) (c3 c) eps t) (Ioc (-π) π) := by
    intro x hx
    dsimp [Damp.diffSquare]
    rw [G_profile hU he hc (x := x+t)
          ⟨by linarith [ht.1,hx.1,pi_pos], by linarith [ht.2,hx.2]⟩,
        G_profile hU he hc (x := x)
          ⟨by linarith [hx.1,pi_pos],by linarith [hx.2,pi_pos]⟩,
        sub_sq_comm]
  rw [setIntegral_congr_fun measurableSet_Ioc hE]
  exact mul_le_of_le_one_left (integral_nonneg hn)
    ((div_le_one (by positivity)).mpr (by linarith [pi_gt_three]))

lemma G_energy (hU : ∀ i, 0 < U i) (he : 0 < eps) (hc : ∀ i, c i ∈ Icc (-π) π) :
    IntegrableOn (fun t => Etrans (G U c eps) t / (t*√t)) (Ioc (0:ℝ) π) ∧
    (∫ t in Ioc (0:ℝ) π, Etrans (G U c eps) t / (t*√t)) ≤ 6144 * ∑ i, √(U i) := by
  have hu : ∀ i, 0 < U3 U i := fun i => hU _
  obtain ⟨hi,hb⟩ := Damp.max_profile_energy (c := c3 c) hu he
  have hir := hi.mono_set (Ioc_subset_Ioi_self (b := π))
  have hn : ∀ t ∈ Ioc (0:ℝ) π, 0 ≤ Etrans (G U c eps) t / (t*√t) :=
    fun t ht => div_nonneg (Etrans_nn _ _) (mul_nonneg ht.1.le (sqrt_nonneg _))
  have hle := fun t (ht : t ∈ Ioc (0:ℝ) π) =>
    div_le_div_of_nonneg_right (G_Etrans_bound hU he hc ht)
      (mul_nonneg ht.1.le (sqrt_nonneg t))
  have hE : IntegrableOn (fun t => Etrans (G U c eps) t / (t*√t)) (Ioc (0:ℝ) π) := by
    refine Integrable.mono' hir ?_ ?_
    · exact ((Etrans_C (G_cont hU he)).measurable.div (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (hn _ ht)]
      exact hle t ht
  refine ⟨hE,(setIntegral_mono_on hE hir measurableSet_Ioc hle).trans ?_⟩
  refine (setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall fun _ h => h.1)).trans (hb.trans ?_)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (le_of_lt ht) (sqrt_nonneg _))
  · rw [U3sum]
    linarith

#print axioms G_int
#print axioms G_energy
end Circ
end
