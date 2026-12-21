import LocalBernstein
import CircBasic
import Poiss

open MeasureTheory Polynomial Set

namespace Circ

private theorem radius_bd {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    0 < ‖1 - (r:ℂ)*e t‖ := by
  have h := norm_sub_norm_le (1:ℂ) ((r:ℂ)*e t)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,norm_e,mul_one] at h
  exact lt_of_lt_of_le (sub_pos.mpr hr') h

private theorem kernel_majorant {r L : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 1-r ≤ L) {t : ℝ} (ht : ‖1 - e t‖ ≤ L) :
    1-r ≤ 4 * L^2 * P r t := by
  have he : ‖e t - (r:ℂ)*e t‖ = 1-r := by
    rw [← one_sub_mul, norm_mul,norm_e,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have hu : ‖1 - (r:ℂ)*e t‖ ≤ 2*L := by linarith [norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (e t) ((r:ℂ)*e t)]
  have hk : 1-r ≤ 1-r^2 := by nlinarith
  rw [P, ← mul_div_assoc, le_div_iff₀ (pow_pos (radius_bd hr hr' t) 2)]
  calc
    _ ≤ (1-r) * (2*L)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by linarith)
    _ = 4 * L^2 * (1-r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

private theorem kernel_mass {H : ℝ → ℝ} (hc : Continuous H) (hn : ∀ t, 0 ≤ H t)
    {r L x : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 1-r ≤ L) {I : Set ℝ} (hI : ∀ y ∈ I, ‖1 - e (x-y)‖ ≤ L) :
    (1-r) * (∫ y in I, H y ∂μ) ≤ 4*L^2 * ∫ y, P r (x-y) * H y ∂μ := by
  let J := { y : ℝ | ‖1 - e (x-y)‖ ≤ L }
  have hJ : MeasurableSet J := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hsub : I ⊆ J := hI
  let K := fun y => P r (x-y) * H y
  have hK : Integrable K μ := by
    refine int_cont (Continuous.mul ?_ hc)
    unfold P
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    exact fun y => (pow_pos (radius_bd hr hr' _) 2).ne'
  have hK0 (y : ℝ) : 0 ≤ K y :=
    mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg _)) (hn _)
  calc
    _ ≤ (1-r) * ∫ y in J, H y ∂μ := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact setIntegral_mono_set (int_cont hc).integrableOn
        (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hsub)
    _ ≤ 4*L^2 * ∫ y in J, K y ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on ((int_cont hc).const_mul _).integrableOn
        (hK.const_mul _).integrableOn hJ ?_
      intro y hy
      change (1-r) * H y ≤ 4*L^2 * (P r (x-y) * H y)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (kernel_majorant hr hr' hL hy) (hn y)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hK (Filter.Eventually.of_forall hK0)) (by positivity)


private theorem interior_mass (A : ℂ[X]) (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    {N : ℕ} (hN : A.natDegree < N) {x r : ℝ} (hx : 1/2 ≤ ‖A.eval (e x)‖)
    (hr : 0 ≤ r) (hr' : r < 1) (hrN : (1-r) * (16*N) = 1) :
    -2*Real.log ‖A.eval ((r:ℂ) * e x)‖ ≤ 6 := by
  have h1 : ‖e x - (r:ℂ)*e x‖ = 1-r := by
    rw [← one_sub_mul, norm_mul,norm_e,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have h2 : ‖(r:ℂ) * e x‖ ≤ 1 := by
    rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact hr'.le
  have hb := bernstein A hA hN (norm_e x).le h2
  rw [h1] at hb
  have hl : 1/4 ≤ ‖A.eval ((r:ℂ) * e x)‖ := by
    linarith [norm_sub_norm_le (A.eval (e x)) (A.eval ((r:ℂ) * e x))]
  have hp : 0 < ‖A.eval ((r:ℂ) * e x)‖ := by linarith
  have hi : ‖A.eval ((r:ℂ) * e x)‖⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  linarith


theorem log_mass (A : ℂ[X]) (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    {N : ℕ} (hN : A.natDegree < N) (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → A.eval z ≠ 0)
    {x L : ℝ} (hx : 1/2 ≤ ‖A.eval (e x)‖) (hL : 1/(16*N) ≤ L)
    {I : Set ℝ} (hI : ∀ y ∈ I, ‖1 - e (x-y)‖ ≤ L) :
    (∫ y in I, -2 * Real.log ‖A.eval (e y)‖ ∂μ) ≤ 1024 * N * L^2 := by
  let r : ℝ := 1-1/(16*N)
  have hNp : (1 : ℝ) ≤ N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have h1 : 1-r = 1/(16*N) := by unfold r; ring
  have hrN : (1-r)*(16*N) = 1 := by rw [h1,div_mul_cancel₀ _ (by linarith)]
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ) < 16*N)).mpr (by linarith))
  have hr' : r < 1 := by unfold r; exact sub_lt_self _ (by positivity)
  let H := fun t => -2 * Real.log ‖A.eval (e t)‖
  have hc : Continuous H := by
    exact continuous_const.mul ((A.differentiable.continuous.comp e_cont).norm.log
      (fun t => norm_ne_zero_iff.mpr (hz (e t) (norm_e t).le)))
  have hn (t : ℝ) : 0 ≤ H t := mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos (norm_nonneg _) (hA (e t) (norm_e t)))
  have he : (∫ y, P r (x-y) * H y ∂μ) = -2 * Real.log ‖A.eval ((r:ℂ) * e x)‖ := by
    rw [log_poisson A hz hr hr' x, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun y => by unfold H; ring))
  have hkm := kernel_mass hc hn hr hr' (by rwa [h1] : 1-r ≤ L) hI
  rw [he] at hkm
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr')
  refine hkm.trans ((mul_le_mul_of_nonneg_left (interior_mass A hA hN hx hr hr' hrN)
    (by positivity : 0 ≤ 4*L^2)).trans ?_)
  calc
    _ ≤ (1-r) * (16*N) * (64*L^2) := by rw [hrN]; nlinarith [sq_nonneg L]
    _ = _ := by ring

end Circ
#print axioms Circ.log_mass

