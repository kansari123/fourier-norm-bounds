import FourierImports

open Filter Topology MeasureTheory Set
namespace Sharp

/-- Uniform continuity on the unit interval controls the integrated error on each
  grid segment. We include the final grid point in the samples. -/
theorem grid_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (n+1), f (j / (n : ℝ))) / (n:ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
  have h : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (j / (n : ℝ))) / (n:ℝ))
      atTop (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn (s := Icc 0 1)))
      (ε / 2) (by positivity)
    filter_upwards [eventually_gt_atTop 0, tendsto_one_div_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd)] with n hn hnδ
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let a (i : ℕ) : ℝ := i / (n:ℝ)
    have a0 : a 0 = 0 := by simp [a]
    have an : a n = 1 := div_self hn'.ne'
    have hs : (∑ i ∈ Finset.range n, ∫ x in a i..a (i+1), f x) =
        ∫ x in (0:ℝ)..1, f x := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (a := a)
        (fun i _ => hf.intervalIntegrable (a i) (a (i+1))), a0, an]
    rw [Real.dist_eq, ← hs, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
    apply lt_of_le_of_lt (b := ∑ _i ∈ Finset.range n, ε / 2 * (1 / (n:ℝ)))
    · apply Finset.sum_le_sum
      intro i hi
      have hstep : a (i+1) - a i = 1 / (n:ℝ) := by simp [a, add_div]
      have hstep' : a i ≤ a (i+1) := by linarith [show 0 < 1 / (n:ℝ) by positivity]
      have hi0 : 0 ≤ a i := by unfold a; positivity
      have hi1 : a (i+1) ≤ 1 := by
        rw [← an]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (show i+1 ≤ n from Finset.mem_range.mp hi)) hn'.le
      have hbound : ∀ x ∈ uIoc (a i) (a (i+1)), ‖f (a i) - f x‖ ≤ ε / 2 := by
        rw [uIoc_of_le hstep']
        intro x hx
        have hx1 : a i < x := hx.1
        have hx2 : x ≤ a (i+1) := hx.2
        rw [← dist_eq_norm]
        apply le_of_lt (hu (a i) ⟨hi0, hstep'.trans hi1⟩ x
          ⟨hi0.trans hx1.le, hx2.trans hi1⟩ ?_)
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx1.le)]
        change 1 / (n:ℝ) < δ at hnδ
        linarith
      have H := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [intervalIntegral.integral_sub (intervalIntegrable_const)
            (hf.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
          hstep, abs_of_pos (by positivity : (0:ℝ) < 1 / n), Real.norm_eq_abs] at H
      rw [show 1 / (n:ℝ) * f (a i) = f (a i) / n by ring] at H
      exact H
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show (n:ℝ) * (ε / 2 * (1 / n)) = ε / 2 by field_simp; ring]
      exact half_lt_self hε
  have h' : Tendsto (fun n : ℕ => f 1 / (n:ℝ)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs := h.add h'
  rw [add_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [Finset.sum_range_succ, add_div, div_self hn'.ne']

end Sharp
