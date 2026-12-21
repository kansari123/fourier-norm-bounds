import FourierImports

/-! Reflection of an inner zero preserves boundary norm, increasing the
absolute value at zero if the polynomial has nonzero constant term. -/
namespace FR
open Polynomial
open scoped ComplexConjugate

private theorem reflect_norm (z a : ℂ) (hz : ‖z‖ = 1) :
    ‖1 - conj a * z‖ = ‖z - a‖ := by
  have hh : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  rw [show 1 - conj a * z = z * conj (z-a) by
    rw [map_sub, mul_sub, hh, mul_comm z (conj a)], norm_mul, Complex.norm_conj, hz, one_mul]

theorem flip_root (P : ℂ[X]) (hp : P.eval 0 ≠ 0)
    (a : ℂ) (ha : ‖a‖ < 1) (he : P.eval a = 0) :
    ∃ Q : ℂ[X], Q.natDegree ≤ P.natDegree ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ = ‖P.eval z‖) ∧ ‖P.eval 0‖ < ‖Q.eval 0‖ := by
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from he)
  rw [hR] at hp ⊢
  simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at hp
  have hr := right_ne_zero_of_mul hp
  have hr' : R ≠ 0 := by intro hr0; simp [hr0] at hr
  refine ⟨(1 - C (conj a) * X) * R, ?_, ?_, ?_⟩
  · rw [natDegree_mul (X_sub_C_ne_zero _) hr', natDegree_X_sub_C]
    apply natDegree_mul_le.trans
    exact Nat.add_le_add_right ((natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))) _
  · intro z hz
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one, norm_mul, reflect_norm z a hz]
  · simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one, zero_sub, mul_zero, sub_zero,
      one_mul, norm_mul, norm_neg]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hr) ha

end FR
