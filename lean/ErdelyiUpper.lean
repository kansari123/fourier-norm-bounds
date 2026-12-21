import Universal
import EClaims

/-! The prior explicit hypothesis is discharged here. In particular, none
of the conclusions in the final module has an analytic input. -/
open Real MeasureTheory Polynomial Filter Finset
noncomputable section
namespace Weighted

theorem uniform_certificate : Family := by
  let K : ℝ := 200000000
  have hK : 0 < K := by unfold K; norm_num
  refine ⟨276*K+256*K^2, by positivity, ?_⟩
  intro s hs
  unfold Certificate
  obtain ⟨M,hM⟩ := exists_nat_gt (2*K*(s:ℝ)^2)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (100*s)] with N hb hn
  intro ξ hξ
  obtain ⟨F,hdeg,hroots,hfull,hzero,hw⟩ := Circ.annihilator hs hn ξ hξ
  have hN : 2 ≤ N := by omega
  refine ⟨F.coeff, fun i => ?_, ?_, ?_⟩
  · rw [← eval_eq_sum_range' hdeg]
    exact hroots i
  · have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have ht : 2*K*(s:ℝ)^2 < N := lt_of_lt_of_le hM (by exact_mod_cast hb)
    have hq : K*(s:ℝ)^2/N ≤ 1/2 := (div_le_iff₀ hp).mpr (by linear_combination ht.le / 2)
    change 1 - ‖F.coeff 0‖ ≤ K*(s:ℝ)^2/N at hzero
    linarith
  · refine Damp.bridge_estimate hs hN F.coeff hK.le hfull hzero (hw.trans ?_)
    have h : (10000000000000:ℝ) ≤ 136*K + 128*K^2 := by unfold K; norm_num
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

theorem weighted_fourier : ∃ C : ℝ, 0<C ∧ ∀ s : ℕ, 0<s →
    ∀ (a : Fin s → ℂ) (v : Fin s → ℝ), ‖RealWave a v 0‖^2 ≤
    C*s * ∫ t in (0:ℝ)..1, ‖RealWave a v t‖^2 / ((s:ℝ)⁻¹ + √t) := by
  obtain ⟨C,hC,h⟩ := uniform_certificate
  refine ⟨4*C, by positivity, fun s hs a v => ?_⟩
  have hu := rescale hs hC (h s hs) a v 1 0
  simpa [EPeak.Weighted] using hu
end Weighted
end
#print axioms Weighted.uniform_certificate
#print axioms Weighted.weighted_fourier
