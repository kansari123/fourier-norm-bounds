import Poiss
import Jensen
import Fejer
import CircKernel

/-! A uniform lower bound for the constant coefficient of the damped product.
The two factors enter through their mean logarithmic losses. -/
open Real MeasureTheory Set Polynomial
noncomputable section
namespace Circ

theorem mean_log_loss (A : ℂ[X]) (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → A.eval z ≠ 0) :
    (∫ x, -2 * Real.log ‖A.eval (e x)‖ ∂μ) = -2 * Real.log ‖A.eval 0‖ := by
  have h := log_poisson A hz (r := 0) le_rfl zero_lt_one 0
  simp [P] at h
  rw [integral_const_mul, h]

private lemma log_loss_cont (A : ℂ[X]) (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → A.eval z ≠ 0) :
    Continuous (fun x => -2 * Real.log ‖A.eval (e x)‖) :=
  continuous_const.mul ((A.continuous.comp e_cont).norm.log fun y =>
    norm_ne_zero_iff.mpr (hz _ (norm_e y).le))

lemma loss_D {N : ℕ} (hN : 0 < N) {G : ℝ → ℝ} (hG : Continuous G)
    (D : ℂ[X]) (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0)
    (hd : ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G z)) x)
    :
    -2 * Real.log ‖D.eval 0‖ ≤ ∫ x, G x ∂μ := by
  have hmean := T_mean (Φ_cont N) (Φ_per N) (Φ_int_sub hN) hG
  rw [← mean_log_loss D hz, ← hmean]
  apply integral_mono (int_cont (log_loss_cont D hz)) (int_cont (T_cont (Φ_cont N) hG))
  intro x
  have h := log_jensen (Φ_cont N) (Φ_nonneg N) (Φ_int_sub hN) hG x
  rw [← hd x, Real.log_pow, Nat.cast_ofNat, ← neg_mul] at h
  exact h

theorem zero_bound {s N : ℕ} (hs : 0 < s) (hN : 0 < N)
    {A B D : ℂ[X]} (h0 : A.eval 0 = B.eval 0)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0)
    {G : ℝ → ℝ} (hG : Continuous G)
    (he : ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G z)) x)
    (hg : (∫ x, G x ∂μ) ≤ 8 * 16777216 * (s:ℝ)^2 / N)
    (hh : (∫ x, -2 * Real.log ‖B.eval (e x)‖ ∂μ) ≤
      16 * (s:ℝ) / N + 16777216 * (s:ℝ)^2 / N)
    :
    1 - ‖(A * D).eval 0‖ ≤ 200000000 * (s:ℝ)^2 / N := by
  rw [mean_log_loss B hb] at hh
  have h2 := (loss_D hN hG D hd he).trans hg
  have hbp := norm_pos_iff.mpr (hb 0 (by simp))
  have hdp := norm_pos_iff.mpr (hd 0 (by simp))
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hbp hdp)
  rw [Real.log_mul hbp.ne' hdp.ne'] at hlog
  rw [eval_mul,h0,norm_mul]
  have h3 : (s:ℝ)/N ≤ (s:ℝ)^2/N := by
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have h4 : 0 ≤ (s:ℝ)^2/N := by positivity
  simp only [mul_div_assoc] at hh h2 ⊢
  linarith only [hh,h2,hlog,h3,h4]

end Circ
end
#print axioms Circ.zero_bound
