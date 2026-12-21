import CircParseval
import EDampRadial

/-! Parseval on the boundary and at a contracted radius, with the exact
normalization used in the integrated coefficient estimate. -/
open Real MeasureTheory Set Polynomial Finset
noncomputable section
namespace Circ

private lemma boundary_energy {n : ℕ} (F : ℂ[X]) (hd : F.natDegree < n) :
    (∫ x, ‖F.eval (e x)‖^2 ∂μ) = ∑ j ∈ Finset.range n, ‖F.coeff j‖^2 := by
  simpa only [Complex.ofReal_one, one_mul, one_pow, mul_one] using parseval F hd 1

theorem moment_eq {N : ℕ} (F : ℂ[X]) (hd : F.natDegree < 2*N+1) (h : ℝ) :
    Damp.moment N F.coeff 2 h = ((∫ x, ‖F.eval (e x)‖^2 ∂μ) -
      (∫ x, ‖F.eval ((Real.exp (-h):ℂ)*e x)‖^2 ∂μ)) / (h*√h) := by
  rw [boundary_energy F hd, parseval F hd, ← Finset.sum_sub_distrib, Finset.sum_div]
  unfold Damp.moment
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (Real.exp (-h) ^ j)^2 = Real.exp (-(h * (2 * (j:ℝ)))) := by
    rw [← Real.exp_nat_mul, sq, ← Real.exp_add]
    congr 1
    ring
  rw [Damp.screen, he, ← mul_div_assoc, mul_sub, mul_one]

theorem coeff_mass {N : ℕ} (F : ℂ[X]) (hd : F.natDegree < 2*N+1)
    (hu : ∀ x, ‖F.eval (e x)‖ ≤ 1) :
    ∑ j ∈ Finset.range (2*N+1), ‖F.coeff j‖^2 ≤ 1 := by
  rw [← boundary_energy F hd]
  have h : ∀ x, ‖F.eval (e x)‖^2 ≤ (1:ℝ) := fun x =>
    pow_le_one₀ (norm_nonneg _) (hu x)
  have hi := int_cont ((F.continuous.comp e_cont).norm.pow 2)
  exact (integral_mono hi (integrable_const 1) h).trans_eq (by simp)

end Circ
end
#print axioms Circ.moment_eq
#print axioms Circ.coeff_mass
