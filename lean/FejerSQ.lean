import FejerQuad
import FourierImports

open Real MeasureTheory Set Finset
open scoped ComplexConjugate
noncomputable section
namespace Circ
variable {N : ℕ}

def fejerLinear (z : Fin N → ℂ) :
    ((Fin N → Fin N → ℂ) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun M := ∑ i, ∑ j, (z i * conj (z j) * M i j).re
    map_add' M R := by simp [mul_add, Finset.sum_add_distrib]
    map_smul' t M := by
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, Complex.real_smul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm, Complex.re_ofReal_mul]
  }

def fejerMatrix (a : ℝ) (u : Fin N → ℂ) : Fin N → Fin N → ℂ :=
  fun i j => a * u i * conj (u j)

lemma fejerLinear_eval (a : ℝ) (z u : Fin N → ℂ) :
    fejerLinear z (fejerMatrix a u) = a * ‖∑ i, z i * u i‖ ^ 2 := by
  let w := ∑ i, z i * u i
  have he : a * ‖w‖^2 = ((a:ℂ) * (w * conj w)).re := by
    rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    simp
  rw [he]
  change (∑ i, ∑ j, (z i * conj (z j) * fejerMatrix a u i j).re) =
    ((a:ℂ) * (w * conj w)).re
  simp only [w, map_sum, Finset.sum_mul, Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [fejerMatrix,map_mul]
  congr 1
  ring

theorem fejer_quadrature {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : Set ℝ} (hs : IsCompact s) (hν : ∀ᵐ y ∂ν, y ∈ s)
    (a : ℝ → ℝ) (u : ℝ → Fin N → ℂ) (ha : Continuous a) (hu : Continuous u) :
    ∃ (r : ℕ) (x w : Fin r → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ z : Fin N → ℂ, (∫ y, a y * ‖∑ j, z j * u y j‖ ^ 2 ∂ν) =
        ∑ k, w k * (a (x k) * ‖∑ j, z j * u (x k) j‖ ^ 2) := by
  let F y := fejerMatrix (a y) (u y)
  have hF : Continuous F := by unfold F fejerMatrix; simp_rw [← Complex.star_def]; fun_prop
  have hi : Integrable F ν := by
    have h : IntegrableOn F s ν := hF.continuousOn.integrableOn_compact hs
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hν] at h
  obtain ⟨r,x,w,hw,h1,h⟩ := quad_vector hs hν hF hi
  refine ⟨r,x,w,hw,h1,fun z => ?_⟩
  simpa only [F, fejerLinear_eval] using h (fejerLinear z)
end Circ
end
