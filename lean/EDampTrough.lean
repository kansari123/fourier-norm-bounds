import EDamp

/-! Real-variable estimates for the logarithmic troughs in Lemma 2.
The envelope gives a common integrable bound for the squared logarithm
and for its translation difference, even without a small-distance cutoff. -/
open Real Set MeasureTheory
noncomputable section
namespace Damp

lemma log_aux {x : ℝ} (hx : 0 ≤ x) :
    (Real.log (1+x))^2 ≤ 32 * √x * min 1 x := by
  have hu : 0 < 1+x := by positivity
  have hn : 0 ≤ Real.log (1+x) := log_nonneg (by linarith)
  rcases le_total x 1 with h | h
  · have h1 : Real.log (1+x) ≤ x := by linarith [log_le_sub_one_of_pos hu]
    have h2 : x ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [min_eq_right h]
    exact (sq_le_sq₀ hn hx |>.mpr h1).trans (by nlinarith)
  · rw [min_eq_left h, mul_one]
    have ha : √(1+x) ≤ 2*√x := by
      exact Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith [Real.sq_sqrt hx]⟩
    have hb := log_le_sub_one_of_pos (by positivity : 0 < √(√(1+x)))
    rw [Real.log_sqrt (by positivity), Real.log_sqrt hu.le] at hb
    have hc : Real.log (1+x) ≤ 4*√(√(1+x)) := by linarith
    refine (sq_le_sq₀ hn (by positivity) |>.mpr hc).trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith

def envelope (t x : ℝ) := (Real.log (1+t/x))^2

lemma envelope_le {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    envelope t x ≤ 32 * t * √t * cap t x := by
  unfold envelope cap
  apply (log_aux (div_nonneg ht.le hx.le)).trans
  rw [Real.sqrt_div ht.le]
  rcases le_total x t with h | h
  · rw [min_eq_left ((one_le_div hx).mpr h), min_eq_right ((div_le_one ht).mpr h)]
    apply le_of_eq
    field_simp
    ring_nf
  · rw [min_eq_right ((div_le_one hx).mpr h), min_eq_left ((one_le_div ht).mpr h)]
    apply le_of_eq
    field_simp
    ring_nf

theorem envelope_int {t : ℝ} (ht : 0 < t) :
    IntegrableOn (envelope t) (Ioi 0) ∧
    (∫ x in Ioi 0, envelope t x) ≤ 128 * t := by
  have hm : IntegrableOn (fun x => 32 * t * √t * cap t x) (Ioi 0) :=
    Integrable.const_mul (cap_int ht).1 _
  have hi : IntegrableOn (envelope t) (Ioi 0) := by
    refine Integrable.mono' hm ?_ ?_
    · unfold envelope
      apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (show 0 ≤ envelope t x from sq_nonneg _)]
      exact envelope_le ht hx
  refine ⟨hi, (setIntegral_mono_on hi hm measurableSet_Ioi
      (fun _ hx => envelope_le ht hx)).trans_eq ?_⟩
  rw [integral_const_mul, (cap_int ht).2]
  field_simp
  ring

def trough (U eps d : ℝ) := max 0 (Real.log (U/(d+eps)))

lemma trough_nonneg (U eps d : ℝ) : 0 ≤ trough U eps d := le_max_left _ _

lemma trough_far {U eps d : ℝ} (hU : 0 < U) (he : 0 < eps) (hd : 0 < d) :
    (trough U eps d)^2 ≤ envelope U d := by
  unfold envelope
  refine (sq_le_sq₀ (trough_nonneg _ _ _) (Real.log_nonneg (by exact le_add_of_nonneg_right (by positivity) : 1 ≤ 1 + U/d))).mpr ?_
  apply max_le (Real.log_nonneg (by exact le_add_of_nonneg_right (by positivity)))
  refine Real.log_le_log (by positivity) ?_
  exact (div_le_div_of_nonneg_left hU.le hd (by linarith : d ≤ d+eps)).trans (by linarith)

lemma trough_osc {U eps x y h : ℝ} (hU : 0 < U) (he : 0 < eps)
    (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) (hxy : y ≤ x+h) :
    trough U eps x - trough U eps y ≤ Real.log (1+h/x) := by
  have h1 : 0 ≤ Real.log (1+h/x) := Real.log_nonneg (by exact le_add_of_nonneg_right (by positivity))
  rw [sub_le_iff_le_add]
  apply max_le (add_nonneg h1 (trough_nonneg _ _ _))
  refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hU.le (mul_nonneg hx.le (sub_nonneg.mpr hxy)),
    mul_nonneg hU.le (mul_nonneg he.le hh.le)]

/-- One translation difference is dominated by the sum of two envelopes. -/
lemma trough_difference {U eps x y h : ℝ} (hU : 0 < U) (he : 0 < eps)
    (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) (hxy : |x-y| ≤ h) :
    (trough U eps x - trough U eps y)^2 ≤ envelope h x + envelope h y := by
  obtain ⟨h0,h1⟩ := abs_le.mp hxy
  rcases le_total (trough U eps y) (trough U eps x) with ha | ha
  · refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
    exact (sq_le_sq₀ (sub_nonneg.mpr ha) (Real.log_nonneg (show 1 ≤ 1+h/x from le_add_of_nonneg_right (by positivity)))).mpr
      (trough_osc hU he hx hy hh (by linarith))
  · rw [sub_sq_comm]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    exact (sq_le_sq₀ (sub_nonneg.mpr ha) (Real.log_nonneg (show 1 ≤ 1+h/y from le_add_of_nonneg_right (by positivity)))).mpr
      (trough_osc hU he hy hx hh (by linarith))

end Damp
end
#print axioms Damp.envelope_int
#print axioms Damp.trough_difference
