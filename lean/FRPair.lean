import FourierImports

/-! Elementary norm-preserving transformations for spectral factors. -/

namespace FR
open Polynomial
open scoped ComplexConjugate
noncomputable section

theorem strip_zero (P : ℂ[X]) (hp : P ≠ 0) :
    ∃ Q : ℂ[X], Q.natDegree ≤ P.natDegree ∧ Q.eval 0 ≠ 0 ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ = ‖P.eval z‖ := by
  obtain ⟨Q,hq,he⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  refine ⟨Q, natDegree_le_of_dvd (dvd_of_mul_left_eq _ hq.symm) hp,
    mt (dvd_iff_isRoot.mpr) he, ?_⟩
  intro z hz
  conv_rhs => rw [hq]
  simp [norm_mul, norm_pow, hz]

private theorem unitary (a b x y : ℂ) :
    ‖conj a * x + conj b * y‖^2 + ‖b * x - a * y‖^2 =
      (‖a‖^2 + ‖b‖^2) * (‖x‖^2 + ‖y‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem gain_pair {n : ℕ} (P Q : ℂ[X]) (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n)
    (hne : Q ≠ 0) :
    ∃ A B : ℂ[X], A.natDegree ≤ n ∧ B.natDegree ≤ n ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖^2 + ‖B.eval z‖^2 = ‖P.eval z‖^2 + ‖Q.eval z‖^2) ∧
      ‖P.eval 0‖ < ‖A.eval 0‖ := by
  obtain ⟨U, hu, h0, he⟩ := strip_zero Q hne
  let a := P.eval 0
  let b := U.eval 0
  let D := ‖a‖^2 + ‖b‖^2
  have hb : 0 < ‖b‖^2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
  have hd : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) hb
  let c := (↑(Real.sqrt D) : ℂ)⁻¹
  let A := C c * (C (conj a) * P + C (conj b) * U)
  let B := C c * (C b * P - C a * U)
  have hv (z : ℂ) : ‖A.eval z‖^2 + ‖B.eval z‖^2 = ‖P.eval z‖^2 + ‖U.eval z‖^2 := by
    simp only [A, B, eval_mul, eval_add, eval_sub, eval_C]
    rw [norm_mul c, norm_mul c, mul_pow, mul_pow, ← mul_add, unitary, ← mul_assoc]
    have hc : ‖c‖^2 * D = 1 := by
      rw [show c = (↑(Real.sqrt D) : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_of_nonneg
        (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
    rw [show ‖a‖^2 + ‖b‖^2 = D from rfl, hc, one_mul]
  have hu' : U.natDegree ≤ n := hu.trans hq
  refine ⟨A, B, (natDegree_C_mul_le _ _).trans (natDegree_add_le _ _ |>.trans
    (max_le ((natDegree_C_mul_le _ _).trans hp) ((natDegree_C_mul_le _ _).trans hu'))),
    (natDegree_C_mul_le _ _).trans (natDegree_sub_le _ _ |>.trans
    (max_le ((natDegree_C_mul_le _ _).trans hp) ((natDegree_C_mul_le _ _).trans hu'))),
    fun z hz => by rw [hv z, he z hz], ?_⟩
  have hb0 : B.eval 0 = 0 := by simp only [B, a, b, eval_mul, eval_sub, eval_C]; ring
  have h := hv 0
  rw [hb0, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at h
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h]
  exact lt_add_of_pos_right _ hb

end
end FR
