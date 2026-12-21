import FejerPol
import CircParseval
import FR

/-! A polynomial outer spectral factor for the Fejér mean of a positive
continuous function, with no zero even on the boundary. -/
open Real MeasureTheory Set Finset Polynomial
noncomputable section
namespace Circ

theorem Φ_int {N : ℕ} (hN : 0 < N) : (∫ t, Φ N t ∂μ) = 1 := by
  have h := parseval (dirPol N 1) (dirPol_deg hN _) 1
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h
  simp_rw [Φ_pol]
  rw [integral_div, h, div_eq_iff (by positivity : (N:ℝ) ≠ 0), one_mul]
  calc
    _ = ∑ _j ∈ range N, (1:ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      simp [dirPol_coeff (mem_range.mp hj)]
    _ = N := by simp

theorem Φ_int_sub {N : ℕ} (hN : 0 < N) (x : ℝ) : (∫ y, Φ N (x-y) ∂μ) = 1 :=
  (int_sub _ (Φ_per N) x).trans (Φ_int hN)

theorem fejer_pos {N : ℕ} (hN : 0 < N) {G : ℝ → ℝ} (hG : Continuous G) (x : ℝ) :
    0 < (∫ y, Φ N (x-y) * Real.exp (-G y) ∂μ) := by
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -π ≤ π by linarith [pi_pos])) hG.continuousOn
  have hφ : Continuous (fun y => Φ N (x-y)) := (Φ_cont N).comp (by fun_prop)
  have him : (∫ y, Φ N (x-y) * Real.exp (-G u) ∂μ) ≤
      (∫ y, Φ N (x-y) * Real.exp (-G y) ∂μ) := by
    refine integral_mono_ae (int_cont (hφ.mul continuous_const))
      (int_cont (hφ.mul (hG.neg.rexp))) ?_
    filter_upwards [ae] with y hy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hu hy))) (Φ_nonneg _ _)
  rw [integral_mul_const, Φ_int_sub hN, one_mul] at him
  exact (Real.exp_pos _).trans_le him

theorem fejer_outer {N : ℕ} (hN : 0 < N) {G : ℝ → ℝ} (hG : Continuous G) :
    ∃ D : ℂ[X], D.natDegree < N ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0) ∧
      ∀ x : ℝ, ‖D.eval (e x)‖^2 = ∫ y, Φ N (x-y) * Real.exp (-G y) ∂μ := by
  obtain ⟨r,P,hP,he⟩ := fejer_sq hN hG
  have hne : ∃ i, P i ≠ 0 := by
    by_contra! h
    have hpos := fejer_pos hN hG 0
    rw [he] at hpos
    simp [h] at hpos
  obtain ⟨D,hd,he',hzero⟩ := FR.outer P (N-1) hP hne
  have hd' (x : ℝ) : ‖D.eval (e x)‖^2 = ∫ y, Φ N (x-y) * Real.exp (-G y) ∂μ :=
    (he' (e x) (norm_e x)).trans (he x).symm
  refine ⟨D,by omega,?_,hd'⟩
  intro z hz
  rcases hz.eq_or_lt with hz|hz
  · have hx : e z.arg = z := by
      simpa [e,hz] using Complex.norm_mul_exp_arg_mul_I z
    have hpos := fejer_pos hN hG z.arg
    rw [← hd', hx] at hpos
    intro hz0
    simp [hz0] at hpos
  exact hzero z hz

#print axioms Φ_int_sub
#print axioms Φ_le_min
#print axioms fejer_outer

end Circ
end
