import RadiusBase
import CircKernel

/-! Pointwise logarithmic Poisson representation for the radial
contraction and the damping polynomial, coupled through two applications
of Jensen's inequality. The difference between A and B costs 1/N. -/

open Real MeasureTheory Set Polynomial
noncomputable section
namespace Circ

lemma radius_assembly {K J G H R : ℝ → ℝ} {δ : ℝ}
    (hK : Continuous K) (nK : ∀ x, 0 ≤ K x)
    (uK : ∀ x, (∫ y, K (x-y) ∂μ) = 1) (pK : Function.Periodic K (2*π))
    (hJ : Continuous J) (nJ : ∀ x, 0 ≤ J x)
    (uJ : ∀ x, (∫ y, J (x-y) ∂μ) = 1)
    (hG : Continuous G) (nG : ∀ x, 0 ≤ G x)
    (hH : Continuous H) (nH : ∀ x, 0 ≤ H x)
    (hR : Continuous R)
    (hdelta : ∀ x, exp (-T K H x - T K (T J G) x) ≤ R x + δ) :
    (∫ x, T J (fun z => exp (-G z)) x ∂μ) - (∫ x, R x ∂μ) ≤
      δ + 2*(∫ x, exp (-G x) * min 1 (T K H x) ∂μ) + 8*(err K G + err J G) := by
  let F := T J (fun z => exp (-G z))
  let Y := fun x => exp (-G x) * min 1 (T K H x)
  let V := fun x => T K (fun y => (G y - G x)^2) x
  let W := fun x => T J (fun y => (G y - G x)^2) x
  have hF : Continuous F := T_cont hJ hG.neg.rexp
  have hY : Continuous Y := hG.neg.rexp.mul (continuous_const.min (T_cont hK hH))
  have hV : Continuous V := param_error_cont hK hG
  have hW : Continuous W := param_error_cont hJ hG
  have hV' := hV.add (T_cont hK hW)
  have hY' : Continuous (fun x => δ + 2*Y x) :=
    continuous_const.add (continuous_const.mul hY)
  have hZ : Continuous (fun x => 8 * (V x + T K W x)) := continuous_const.mul hV'
  have hh (x : ℝ) : T K F x - R x ≤ δ + 2*Y x + 8 * (V x + T K W x) := by
    have hj := two_kernel hK nK uK hJ nJ uJ hG nG nH x
    change T K F x - exp (-T K H x - T K (T J G) x) ≤
      2 * exp (-G x) * min 1 (T K H x) + 8 * (V x + T K W x) at hj
    unfold Y
    linarith only [hj, hdelta x]
  have he := integral_mono (int_cont ((T_cont hK hF).sub hR)) (int_cont (hY'.add hZ)) hh
  rw [integral_sub (int_cont (T_cont hK hF)) (int_cont hR),
    T_mean hK pK uK hF, integral_add (int_cont hY') (int_cont hZ),
    integral_add (integrable_const δ) (int_cont (continuous_const.mul hY)),
    integral_const,show μ.real Set.univ = 1 by simp,one_smul,integral_const_mul,integral_const_mul,
    integral_add (int_cont hV) (int_cont (T_cont hK hW)), T_mean hK pK uK hW] at he
  exact he

theorem radius_bound {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {A B D : ℂ[X]} (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖B.eval z‖ ≤ 1)
    (hzB : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0)
    (hAB : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z - B.eval z‖ ≤ 1/(4*(N:ℝ)))
    (hzD : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0)
    {G : ℝ → ℝ} (hG : Continuous G) (nG : ∀ x, 0 ≤ G x)
    (hD : ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G z)) x) :
    (∫ x, ‖(A*D).eval (e x)‖^2 ∂μ) - (∫ x, ‖(A*D).eval ((r:ℂ)*e x)‖^2 ∂μ) ≤
      1/(N:ℝ) + 2*(∫ x, exp (-G x) *
        min 1 (T (P r) (fun y => -2 * Real.log ‖B.eval (e y)‖) x) ∂μ) +
      8*(err (P r) G + err (Φ N) G) := by
  have h := integral_mono (int_cont (((A*D).continuous.comp e_cont).norm.pow 2))
    (int_cont (T_cont (Φ_cont N) hG.neg.rexp)) (boundary_product_upper hA hD)
  refine (sub_le_sub h le_rfl).trans ?_
  refine radius_assembly (P_cont hr hr') (P_nonneg hr hr') (P_int hr hr') (P_per r)
    (Φ_cont N) (Φ_nonneg N) (Φ_int_sub hN) hG nG (poly_circle_lower hzB)
    (radial_H_nonneg hB) ?_ ?_
  · exact ((A*D).continuous.comp (continuous_const.mul e_cont)).norm.pow 2
  · exact radial_product_lower hN hr hr' (P_cont hr hr') (P_nonneg hr hr')
      hA hB hzB hAB hzD hG nG hD

#print axioms radius_bound
end Circ
end
