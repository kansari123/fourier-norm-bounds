import AngularProof
import RadiusIntegral
import FirstPoly
import ArcPack
import ZeroBound

/-! Unconditional uniform coefficient estimates. The radial auxiliary
polynomial B has no zeros on the closed disk. Only A, which has the
prescribed boundary zeros, is used in the final polynomial A * D. -/
open Real MeasureTheory Set Polynomial Finset
noncomputable section
namespace Circ

set_option maxHeartbeats 1000000 in
theorem annihilator {s N : ℕ} (hs : 0<s) (hN : 100*s ≤ N)
    (ξ : Fin s → ℂ) (hξ : ∀ i, ‖ξ i‖ = 1) :
    ∃ F : ℂ[X], F.natDegree < 2*N+1 ∧ (∀ i, F.eval (ξ i) = 0) ∧
      (∑ j ∈ range (2*N+1), ‖F.coeff j‖^2) ≤ 1 ∧
      1 - ‖F.coeff 0‖ ≤ 200000000 * (s:ℝ)^2 / N ∧
      (∑ j ∈ range (2*N+1), √(j:ℝ) * ‖F.coeff j‖^2) ≤ 10000000000000*(s:ℝ)/√(N:ℝ) := by
  have hn : 0 < N := by omega
  obtain ⟨A,B,da,db,az,ha,hb,hzb,h0,hab,hbmass⟩ := firstPoly hs hN ξ hξ
  obtain ⟨m,c,L,U,R,hm,hc,hL,hl,hU,hsum,hUs,hu,hR,nR,hri,hcov⟩ :=
    arc_pack hs hN B db hzb hb hbmass
  letI : NeZero m := ⟨hm.ne'⟩
  have he : 0 < 1/(N:ℝ) := by positivity
  have hg := G_cont (c := c) hU he
  have ng := G_nn U c (1/(N:ℝ))
  obtain ⟨D,dd,hzd,hd⟩ := fejer_outer hn hg
  change ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G U c (1/(N:ℝ)) z)) x at hd
  have hdeg : (A*D).natDegree < 2*N+1 := natDegree_mul_le.trans_lt (by omega)
  refine ⟨A*D, hdeg, fun i => by rw [eval_mul, az, zero_mul], coeff_mass _ hdeg ?_, ?_, ?_⟩
  · intro x
    rw [eval_mul,norm_mul]
    exact mul_le_one₀ (ha _ (norm_e x).le) (norm_nonneg _)
      (fejer_disc hn hg ng hd (norm_e x).le)
  · let H := fun y => -2*Real.log ‖B.eval (e y)‖
    have hH : Continuous H := continuous_const.mul ((B.continuous.comp e_cont).norm.log
      (fun x => norm_ne_zero_iff.mpr (hzb _ (norm_e x).le)))
    have nH : ∀ y, 0 ≤ H y := fun y => mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (Real.log_nonpos (norm_nonneg _) (hb _ (norm_e y).le))
    have htotal := arc_total_le c L U hH nH hR nR hcov hri hUs hu
    have hgt : (∫ x, G U c (1/(N:ℝ)) x ∂μ) ≤ 8 * 16777216 * (s:ℝ)^2 / N := by
      refine (G_int hU he c).trans ?_
      rw [mul_assoc (8:ℝ), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hUs (by norm_num)
    rw [coeff_zero_eq_eval_zero]
    exact zero_bound hs hn h0 hzb hzd hg hd hgt htotal
  · exact radius_integral hs hN hU hc hsum _
      (angular_proof hs hn ha hb hzb hab hzd hdeg hL hl hU hu hR nR hri hcov hd)

end Circ
end
#print axioms Circ.annihilator
