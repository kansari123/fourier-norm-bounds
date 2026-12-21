import EDampBridge

/-!
Fubini's step and the summation over radii. The pointwise variance
inequality, including the angular estimate at a *single* radius, is
the hypothesis. No integrated variance bound is assumed.
-/
open MeasureTheory Set Real Finset Filter
noncomputable section
namespace Damp

def both (U d h : ℝ) := min 1 (√(d / U)) * radial U d h

def angular (U h : ℝ) := ∫ d in Ioi 0, both U d h

local notation "μ₊" => (volume.restrict (Ioi (0:ℝ)))

lemma both_int {U : ℝ} (hU : 0 < U) :
    Integrable (Function.uncurry (both U)) (μ₊.prod μ₊) := by
  have hm : Measurable (Function.uncurry (both U)) := by
    unfold Function.uncurry both radial
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with d hd
    change Integrable (both U d) μ₊
    exact Integrable.const_mul (radial_int hU (show 0 < d from hd)) (min 1 (√(d/U)))
  · refine Integrable.congr (cost_integrable hU) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with d hd
    unfold cost
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with h hh
    exact (Real.norm_of_nonneg (mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg (d/U)))
      (radial_nonneg (d := d) hU (show 0 < h from hh)))).symm

theorem angular_integral {U : ℝ} (hU : 0 < U) :
    IntegrableOn (angular U) (Ioi 0) ∧
    (∫ h in Ioi 0, angular U h) = ∫ d in Ioi 0, cost U d := by
  refine ⟨(both_int hU).integral_prod_right, ?_⟩
  unfold angular
  rw [← integral_integral_swap (both_int hU)]
  apply integral_congr_ae
  filter_upwards with d
  unfold both cost
  rw [integral_const_mul]

theorem angular_log_free {U : ℝ} (hU : 0 < U) :
    (∫ h in Ioi (0:ℝ), ∫ d in Ioi (0:ℝ),
      min 1 (√(d/U)) * (min 1 (h*U/(h^2+d^2)) / (h * √h))) ≤ 16 * √U :=
  (angular_integral hU).2.trans_le (log_free hU)

def moment (N : ℕ) (F : ℕ → ℂ) (rate h : ℝ) :=
  ∑ j ∈ range (2*N+1), ‖F j‖^2 * screen (rate*j) h

lemma moment_int {N : ℕ} (hN : 0 < N) (F : ℕ → ℂ) (rate : ℝ) :
    IntegrableOn (moment N F rate) (Ioc (1/(N:ℝ)) 1) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  exact integrable_finset_sum _ (f := fun j h => ‖F j‖^2 * screen (rate*j) h)
    (fun _ _ => Integrable.const_mul (screen_int hp _) _)

lemma angular_nonneg {U h : ℝ} (hU : 0 < U) (hh : 0 < h) : 0 ≤ angular U h :=
  integral_nonneg fun _ => mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg _))
    (radial_nonneg hU hh)

/-- At each radius we may charge the inner arcs and the residual a common
budget and dominate every other contribution by its scalar Poisson kernel.
The integration over radii and the Fubini exchange are then automatic. -/
theorem integrate_variance {N m : ℕ} (hN : 0 < N)
    {U : Fin m → ℝ} (hU : ∀ i, 0 < U i)
    (F D : ℕ → ℂ) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hv : ∀ h ∈ Ioc (1/(N:ℝ)) 1,
      moment N F 2 h ≤ 4 * moment N D 1 h + B * cap (1/N) h +
        C * ∑ i, angular (U i) h) :
    poiss N (fun j => ‖F j‖^2) 2 ≤ 4 * poiss N (fun j => ‖D j‖^2) 1 +
      4 * B * √(N:ℝ) + C * ∑ i, ∫ d in Ioi 0, cost (U i) d := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht : 0 < 1/(N:ℝ) := by positivity
  let J := Ioc (1/(N:ℝ)) 1
  have hsub : J ⊆ Ioi 0 := fun _ h => lt_trans ht h.1
  have ic := (cap_int ht).1.mono_set hsub
  have ac : (∫ h in J, cap (1/N) h) ≤ 4 * √(N:ℝ) := by
    calc
      _ ≤ ∫ h in Ioi 0, cap (1/N) h := by
        refine setIntegral_mono_set (cap_int ht).1 ?_ hsub.eventuallyLE
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with x hx
        exact cap_nonneg ht hx
      _ = _ := by rw [(cap_int ht).2, Real.sqrt_div zero_le_one, Real.sqrt_one,
        one_div, div_inv_eq_mul]
  have ia (i) (_ : i ∈ Finset.univ) := (angular_integral (hU i)).1.mono_set hsub
  have aa : (∫ h in J, ∑ i, angular (U i) h) ≤ ∑ i, ∫ d in Ioi 0, cost (U i) d := by
    rw [integral_finset_sum _ (f := fun i h => angular (U i) h) ia]
    refine sum_le_sum ?_
    intro i _
    rw [← (angular_integral (hU i)).2]
    refine setIntegral_mono_set (angular_integral (hU i)).1 ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with x hx
    exact angular_nonneg (hU i) hx
  have i1 := Integrable.const_mul (moment_int hN D 1) (4:ℝ)
  have i2 := Integrable.const_mul ic B
  have i3 := Integrable.const_mul (integrable_finset_sum _
      (f := fun i h => angular (U i) h) (μ := volume.restrict J) ia) C
  refine (setIntegral_mono_on (moment_int hN F 2)
    (Integrable.add (Integrable.add i1 i2) i3) measurableSet_Ioc hv).trans ?_
  rw [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul]
  refine add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_left aa hC)
  exact (mul_le_mul_of_nonneg_left ac hB).trans_eq (by ring)

end Damp
end
#print axioms Damp.angular_log_free
#print axioms Damp.integrate_variance
