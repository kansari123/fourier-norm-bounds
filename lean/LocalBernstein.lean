import FourierImports

open Polynomial Metric
namespace Circ

theorem poly_disc (A : ℂ[X]) (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖A.eval z‖ ≤ 1 := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:ℂ) 1)
    isBounded_ball A.differentiable.diffContOnCl ?_ ?_
  · intro w hw
    rw [frontier_ball _ (by norm_num : (1:ℝ) ≠ 0), mem_sphere, dist_zero_right] at hw
    exact hA w hw
  · rwa [closure_ball _ (by norm_num : (1:ℝ) ≠ 0),mem_closedBall,dist_zero_right]

private theorem reverse_eval (A : ℂ[X]) {N : ℕ} (hN : A.natDegree ≤ N)
    {z : ℂ} (hz : z ≠ 0) : ‖(reflect N A).eval z⁻¹‖ * ‖z‖ ^ N = ‖A.eval z‖ := by
  letI := invertibleOfNonzero hz
  have h : (reflect N A).eval z⁻¹ * z^N = A.eval z := by
    simpa only [invOf_eq_inv, Polynomial.eval] using
      eval₂_reflect_mul_pow (RingHom.id ℂ) z N A hN
  rw [← h, norm_mul, norm_pow]

theorem poly_exterior (A : ℂ[X]) (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    {N : ℕ} (hN : A.natDegree ≤ N) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖A.eval z‖ ≤ ‖z‖^N := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : ∀ w : ℂ, ‖w‖ = 1 → ‖(reflect N A).eval w‖ ≤ 1 := by
    intro w hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have h := reverse_eval A hN (inv_ne_zero hw0)
    rw [inv_inv,norm_inv,hw,inv_one,one_pow,mul_one] at h
    rw [h]
    exact hA w⁻¹ (by rw [norm_inv,hw,inv_one])
  have hi : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz
  rw [← reverse_eval A hN hz0]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (poly_disc _ hr hi)
    (pow_nonneg (norm_nonneg z) N)

theorem poly_deriv_bound (A : ℂ[X]) (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    {N : ℕ} (hN : A.natDegree < N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖deriv (fun x => A.eval x) z‖ ≤ 3 * N := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hR : (0 : ℝ) < 1/N := by positivity
  have he : (1/(N:ℝ) + 1)^N ≤ 3 := calc
    _ ≤ Real.exp (1/(N:ℝ)) ^ N := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt hNp)]
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hC : ∀ w ∈ sphere z (1/N), ‖A.eval w‖ ≤ 3 := by
    intro w hw
    by_cases hw' : ‖w‖ ≤ 1
    · linarith [poly_disc A hA hw']
    have h : ‖w‖ ≤ 1/(N:ℝ) + 1 := by
      rw [mem_sphere, dist_eq_norm] at hw
      linarith [norm_sub_norm_le w z]
    exact (poly_exterior A hA hN.le (le_of_not_ge hw')).trans
      ((pow_le_pow_left₀ (norm_nonneg _) h N).trans he)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    A.differentiable.diffContOnCl hC
  simpa only [div_div_eq_mul_div,div_one] using h

theorem bernstein (A : ℂ[X]) (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    {N : ℕ} (hN : A.natDegree < N) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖A.eval z - A.eval w‖ ≤ 3 * N * ‖z - w‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun _ _ => A.differentiableAt) ?_
    (convex_closedBall (0:ℂ) 1) ?_ ?_
  · intro x hx
    exact poly_deriv_bound A hA hN (by simpa using hx)
  · simpa using hw
  · simpa using hz
end Circ
