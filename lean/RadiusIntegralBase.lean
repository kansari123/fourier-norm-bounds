import TrErrorKernels
import TrErrorPoisson
import EDampRadial
import CircKernel
import FejerPol

open Real MeasureTheory Set Finset
noncomputable section
namespace Circ

/-! Radial integration from the one-radius bound, including both
translation errors, to the final weighted coefficient energy. -/

lemma radius_integral_core {s N m : ℕ} [NeZero m] (hs : 1 ≤ s) (hN : 100*s ≤ N)
    {U c : Fin m → ℝ} (hU : ∀ i, 0 < U i) (hc : ∀ i, c i ∈ Icc (-π) π)
    (hB : (∑ i, √(U i)) ≤ 4096*(s:ℝ)/√(N:ℝ)) (F : ℕ → ℂ)
    (hP : ∀ h ∈ Ioc (1/(N:ℝ)) 1, ∀ t ∈ Icc (-π) π,
      P (exp (-h)) t ≤ 512*h/(h^2+t^2))
    (hΦ : ∀ t ∈ Icc (-π) π, Φ N t ≤ 512*(1/(N:ℝ))/((1/(N:ℝ))^2+t^2))
    (hv : ∀ h ∈ Ioc (1/(N:ℝ)) 1,
      Damp.moment N F 2 h ≤ 300000000*(s:ℝ)/N * Damp.cap (1/N) h +
        2000000 * ∑ i, Damp.angular (U i) h +
        8 * (err (P (exp (-h))) (G U c (1/(N:ℝ))) + err (Φ N) (G U c (1/(N:ℝ)))) / (h*√h)) :
    (∑ j ∈ range (2*N+1), √(j:ℝ) * ‖F j‖^2) ≤ 10000000000000*(s:ℝ)/√(N:ℝ) := by
  have hn : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by positivity
  have hns : 0 < √(N:ℝ) := by positivity
  let a : ℝ := 1 / N
  have ha : 0 < a := by unfold a; positivity
  let J := Ioc a 1
  let S := ∑ i, √(U i)
  let g := G U c a
  have hJ : J ⊆ Ioi (0:ℝ) := fun _ hi => ha.trans hi.1
  have ic := (Damp.cap_int ha).1.mono_set hJ
  have ac : (∫ h in J, Damp.cap a h) ≤ 4 * √(N:ℝ) := by
    refine (setIntegral_mono_set (Damp.cap_int ha).1 ?_ hJ.eventuallyLE).trans_eq ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with x hx
      exact Damp.cap_nonneg ha hx
    · rw [(Damp.cap_int ha).2]
      unfold a
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,one_div,div_inv_eq_mul]
  have ia (i) (_ : i ∈ Finset.univ) := (Damp.angular_integral (hU i)).1.mono_set hJ
  have aa : (∫ h in J, ∑ i, Damp.angular (U i) h) ≤ 16 * S := by
    rw [integral_finset_sum _ (f := fun i h => Damp.angular (U i) h) ia]
    unfold S
    rw [Finset.mul_sum]
    refine sum_le_sum ?_
    intro i _
    refine (setIntegral_mono_set (Damp.angular_integral (hU i)).1 ?_ hJ.eventuallyLE).trans
      ((Damp.angular_integral (hU i)).2.trans_le (Damp.log_free (hU i)))
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with x hx
    exact Damp.angular_nonneg (hU i) hx
  have hpk : ∀ h ∈ J, Continuous (P (exp (-h))) := fun h hh =>
    P_cont (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hJ hh)))
  have hpe : (∫ h in J, err (P (exp (-h))) g / (h*√h)) ≤ 24576 * 512 * S :=
    G_err_integrated (K := fun h => P (exp (-h))) hU ha hc ha (by norm_num) hpk
      (fun _ _ => P_per _) hP
  have hfe : err (Φ N) g ≤ 6144 * 512 * √a * S :=
    G_err_fixed hU ha hc (Φ_cont _) (Φ_per _) (by norm_num) ha hΦ
  let B := 300000000*(s:ℝ)/N + 8 * (6144 * 512 * √a * S)
  have hBn : 0 ≤ B := by unfold B S; positivity
  have i1 := Integrable.const_mul ic B
  have i2 := Integrable.const_mul (integrable_finset_sum _
      (f := fun i h => Damp.angular (U i) h) (μ := volume.restrict J) ia) (2000000:ℝ)
  have i3 := Integrable.const_mul (poisson_err_integrable ha (G_cont (c := c) hU ha)) (8:ℝ)
  have hv' : (∫ h in J, Damp.moment N F 2 h) ≤
      B * (4 * √(N:ℝ)) + 2000000 * (16*S) + 8 * (24576 * 512 * S) := by
    refine (setIntegral_mono_on (Damp.moment_int hn F 2)
      (Integrable.add (Integrable.add i1 i2) i3) measurableSet_Ioc ?_).trans ?_
    · intro h hh
      have hh' : 0 < h := hJ hh
      refine (hv h hh).trans ?_
      change 300000000*(s:ℝ)/N * Damp.cap a h + 2000000 * ∑ i, Damp.angular (U i) h +
        8 * (err (P (exp (-h))) g + err (Φ N) g) / (h*√h) ≤
        B * Damp.cap a h + 2000000 * ∑ i, Damp.angular (U i) h +
          8 * (err (P (exp (-h))) g / (h*√h))
      unfold B Damp.cap
      rw [min_eq_left ((one_le_div ha).mpr (le_of_lt hh.1))]
      have hterm := div_le_div_of_nonneg_right hfe (by positivity : 0 ≤ h*√h)
      simp only [div_eq_mul_inv] at hterm ⊢
      linarith only [hterm]
    · rw [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_const_mul,
        integral_const_mul, integral_const_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ac hBn)
        (mul_le_mul_of_nonneg_left aa (by norm_num))) (mul_le_mul_of_nonneg_left hpe (by norm_num))
  have hex : B * (4 * √(N:ℝ)) = 1200000000*(s:ℝ)/√(N:ℝ) + 100663296*S := by
    unfold B a
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one]
    field_simp
    linear_combination 1200000000 * (s:ℝ) * √(N:ℝ) * (Real.sq_sqrt hn'.le)
  rw [hex] at hv'
  have hF := Damp.poiss_lower (N := N) (by omega) (b := fun j => ‖F j‖^2) (fun _ => sq_nonneg _)
  change _ ≤ 8 * (∫ h in J, Damp.moment N F 2 h) at hF
  unfold Damp.energy at hF
  change S ≤ 4096*(s:ℝ)/√(N:ℝ) at hB
  have hr : 0 ≤ (s:ℝ)/√(N:ℝ) := by positivity
  simp only [div_eq_mul_inv] at hv' hF hB hr ⊢
  linarith only [hv',hF,hB,hr]

#print axioms radius_integral_core
end Circ
end
