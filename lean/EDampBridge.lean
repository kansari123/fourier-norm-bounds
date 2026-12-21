import EDampSpectral
import ETransfer

/-! Bridge from the remaining analytic inputs to the certificate used for
the Riemann sum. The construction is conditional. There is no hypothesis
directly bounding the weighted coefficient norm of F. -/

open Real Set Finset Filter MeasureTheory
noncomputable section
namespace Damp

/-- Analytic inputs from the angular part of the argument, for all large
grids and arbitrary prescribed unit nodes. D is an auxiliary polynomial.
R is a bound on the residual term and the central arcs together. -/
def Construction (s : ℕ) (K : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ ξ : Fin s → ℂ, (∀ i, ‖ξ i‖ = 1) →
    ∃ (F D : ℕ → ℂ) (m : ℕ) (U : Fin m → ℝ) (R : ℝ),
      (∀ i, ∑ j ∈ range (2*N+1), F j * (ξ i)^j = 0) ∧
      (∑ j ∈ range (2*N+1), ‖F j‖^2) ≤ 1 ∧
      1 - ‖F 0‖ ≤ K * s^2 / N ∧
      (∑ j ∈ range (2*N+1), √(j:ℝ) * ‖D j‖^2) ≤ K*s/√(N:ℝ) ∧
      (∀ i, 0 < U i) ∧ (∑ i, √(U i)) ≤ K*s/√(N:ℝ) ∧
      R ≤ K*s/√(N:ℝ) ∧
      poiss N (fun j => ‖F j‖^2) 2 ≤
        4 * poiss N (fun j => ‖D j‖^2) 1 + R +
        K * ∑ i, ∫ d in Ioi 0, cost (U i) d

lemma bridge_estimate {N s : ℕ} (hs : 0 < s) (hN : 2 ≤ N) (F : ℕ → ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hfull : (∑ j ∈ range (2*N+1), ‖F j‖^2) ≤ 1)
    (hzero : 1 - ‖F 0‖ ≤ K * (s:ℝ)^2 / N)
    (hweighted : (∑ j ∈ range (2*N+1), √(j:ℝ) * ‖F j‖^2)
      ≤ (136*K + 128*K^2) * s / √(N:ℝ)) :
    (∑ j ∈ (range (2*N+1)).erase 0,
       Weighted.weight s (j / ((2*N : ℕ):ℝ)) * ‖F j‖^2) ≤
       (276*K + 256*K^2)*s/((2*N : ℕ):ℝ) := by
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h0 : 0 ∈ range (2*N+1) := mem_range.mpr (by omega)
  let J := (range (2*N+1)).erase 0
  have he : (∑ j ∈ J, ‖F j‖^2) ≤ 2*(K*(s:ℝ)^2/N) := by
    rw [← sum_erase_add _ _ h0] at hfull
    unfold J
    nlinarith only [hfull, hzero, sq_nonneg (1-‖F 0‖)]
  have he' : (∑ j ∈ J, √(j:ℝ)*‖F j‖^2) ≤ (136*K + 128*K^2)*s/√(N:ℝ) := by
    rw [← sum_erase_add _ _ h0] at hweighted
    simpa [J] using hweighted
  have ha : (s:ℝ)⁻¹ * (∑ j ∈ J, ‖F j‖^2) ≤ 2*K*s/N := by
    apply (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hsp.le)).trans_eq
    field_simp
    ring
  have hb : (∑ j ∈ J, √(j:ℝ)*‖F j‖^2) / √((2*N : ℕ):ℝ)
       ≤ (136*K+128*K^2)*s/N := by
    calc
      _ ≤ ((136*K + 128*K^2)*s/√(N:ℝ)) / √(N:ℝ) := by
        have hnn : 0 ≤ (136*K + 128*K^2)*s/√(N:ℝ) := by positivity
        exact div_le_div₀ hnn he' (by positivity)
          (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N ≤ 2*N)))
      _ = _ := by rw [div_div, Real.mul_self_sqrt hNp.le]
  calc
    _ = (s:ℝ)⁻¹ * (∑ j ∈ J, ‖F j‖^2) +
         (∑ j ∈ J, √(j:ℝ)*‖F j‖^2) / √((2*N : ℕ):ℝ) := by
      rw [Finset.mul_sum, Finset.sum_div, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro j _
      unfold Weighted.weight
      rw [Real.sqrt_div (by positivity)]
      ring
    _ ≤ _ := by
      apply (add_le_add ha hb).trans_eq
      push_cast
      ring

/-- A family with the analytic data in Construction suffices to give the
weighted sampling certificate used by ETransfer. -/
theorem certificate_from_construction {s : ℕ} (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K)
    (h : Construction s K) : Weighted.Certificate s (276*K+256*K^2) := by
  unfold Weighted.Certificate
  obtain ⟨M,hM⟩ := exists_nat_gt (2*K*(s:ℝ)^2)
  filter_upwards [h, eventually_ge_atTop M, eventually_ge_atTop 2] with N hn hbound hN
  intro ξ hξ
  obtain ⟨F,D,m,U,R,hroots,hfull,hzero,hD,hU,hsum,hR,hV⟩ := hn ξ hξ
  refine ⟨F, hroots, ?_, ?_⟩
  · have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have ht : 2*K*(s:ℝ)^2 < N := lt_of_lt_of_le hM (by exact_mod_cast hbound)
    have hq : K*(s:ℝ)^2/N ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  · apply bridge_estimate hs hN F hK hfull hzero
    apply (variance_to_energy hN F D U hU K R hK hV).trans
    calc
      _ ≤ 128 * (K*s/√(N:ℝ)) + 8 * (K*s/√(N:ℝ)) +
             128 * K * (K*s/√(N:ℝ)) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hD (by norm_num))
          (mul_le_mul_of_nonneg_left hR (by norm_num)))
          (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by ring

/-- Weighted endpoint result as a direct consequence of the remaining
angular construction. The integral, units and hypotheses are explicit. -/
theorem endpoint_from_construction {s : ℕ} (hs : 0 < s) {K : ℝ} (hK : 0 < K)
    (h : Construction s K) (a w : Fin s → ℂ) (hw : ∀ i, (w i).re = 0) :
    ‖Weighted.signal a w 0‖^2 ≤ 4*(276*K+256*K^2)*s *
      ∫ t in (0:ℝ)..1, ‖Weighted.signal a w t‖^2 / ((s:ℝ)⁻¹ + √t) :=
  Weighted.endpoint_bound hs (by positivity : 0 < 276*K+256*K^2)
    (certificate_from_construction hs hK.le h) a w hw

end Damp
end
#print axioms Damp.certificate_from_construction
#print axioms Damp.endpoint_from_construction
