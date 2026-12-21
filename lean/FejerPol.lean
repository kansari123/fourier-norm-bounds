import FejerKernel
import CircBasic
import FejerSQ
open Real MeasureTheory Set Finset Polynomial
noncomputable section
namespace Circ

def dirPol (N : ℕ) (u : ℂ) : ℂ[X] := ∑ j ∈ range N, C (u^j) * X^j

lemma dirPol_deg {N : ℕ} (hN : 0 < N) (u : ℂ) : (dirPol N u).natDegree < N := by
  apply lt_of_le_of_lt _ (Nat.sub_lt hN (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  have := mem_range.mp hj
  omega

lemma dirPol_eval (N : ℕ) (u z : ℂ) :
    (dirPol N u).eval z = ∑ j ∈ range N, (z*u)^j := by
  simp only [dirPol,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,mul_pow]
  simp_rw [mul_comm (u^_)]

lemma dirPol_coeff {N j : ℕ} (hj : j < N) (u : ℂ) :
    (dirPol N u).coeff j = u^j := by
  simp only [dirPol, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  simp [hj]

lemma Φ_per (N : ℕ) : Function.Periodic (Φ N) (2*π) := by
  intro t
  simp only [Φ, e_per t]

lemma Φ_pol (N : ℕ) (t : ℝ) : Φ N t = ‖(dirPol N 1).eval (e t)‖^2 / N := by
  simp [Φ,dirPol_eval]

/-- A common positive quadrature for every translate of the Fejér kernel gives
a sum of squared moduli with unchanged degree. -/
theorem fejer_sq {N : ℕ} (hN : 0 < N) {G : ℝ → ℝ} (hG : Continuous G) :
    ∃ (r : ℕ) (P : Fin r → ℂ[X]), (∀ i, (P i).natDegree ≤ N-1) ∧
      ∀ x : ℝ, (∫ y, Φ N (x-y) * Real.exp (-G y) ∂μ) =
        ∑ i, ‖(P i).eval (e x)‖^2 := by
  let a y := Real.exp (-G y) / (N:ℝ)
  let u (y : ℝ) (j : Fin N) := (star (e y))^(j:ℕ)
  have ha : Continuous a := by unfold a; fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  obtain ⟨r,t,w,hw,_,h⟩ := fejer_quadrature isCompact_Icc ae a u ha hu
  let P (i : Fin r) := C ((√(w i * a (t i))):ℂ) * dirPol N (star (e (t i)))
  refine ⟨r,P,?_,?_⟩
  · intro i
    apply (natDegree_C_mul_le _ _).trans
    exact Nat.le_sub_one_of_lt (dirPol_deg hN _)
  intro x
  let z (j : Fin N) := e x^(j:ℕ)
  have he (y : ℝ) : (∑ j, z j * u y j) = (dirPol N (star (e y))).eval (e x) := by
    rw [dirPol_eval, ← Fin.sum_univ_eq_sum_range]
    simp only [u,z,mul_pow]
  have hf (y : ℝ) : Φ N (x-y) * Real.exp (-G y) = a y * ‖∑ j, z j * u y j‖ ^ 2 := by
    rw [he, dirPol_eval, Φ, e_sub]
    unfold a
    ring
  simp_rw [hf]
  rw [h z]
  apply Finset.sum_congr rfl
  intro i _
  have hai : 0 ≤ a (t i) := by unfold a; positivity
  rw [he]
  unfold P
  rw [eval_mul,eval_C,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (mul_nonneg (hw _) hai),mul_assoc]
end Circ
end
