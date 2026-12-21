import ProjLeverage
import FR
import CircParseval
import LocalBernstein

/-!
First stage of the contractive polynomial construction. Projection yields
a vector response with small mean deficit. Its scalar outer factor A has
the specified boundary zeros. A small radial contraction B removes all
zeros from the closed disk and changes the deficit by at most 1/(2N).
-/
namespace Circ
open Polynomial Finset MeasureTheory

private theorem circle_sq_int (P : ℂ[X]) :
    Integrable (fun x => ‖P.eval (e x)‖^2) μ :=
  int_cont ((P.continuous.comp e_cont).norm.pow 2)

private theorem outer_leverage {s N : ℕ} (hs : s < N)
    (ξ : Fin s → ℂ) (hξ : ∀ i, ‖ξ i‖ = 1) :
    ∃ A : ℂ[X], A.natDegree < N ∧
      (∀ i, A.eval (ξ i) = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1) ∧
      (∀ z : ℂ, ‖z‖ < 1 → A.eval z ≠ 0) ∧
      1 - (s:ℝ) / N ≤ ∫ x, ‖A.eval (e x)‖^2 ∂μ := by
  obtain ⟨m, R, hd, he, hu, hm⟩ := Ostro.projection_leverage hs ξ
  have hne : ∃ i, R i ≠ 0 := by
    by_contra! h0
    simp only [h0, coeff_zero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), sum_const_zero] at hm
    have hs' : (s:ℝ) < N := by exact_mod_cast hs
    exact not_le_of_gt (sub_pos.mpr ((div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) s])).mpr hs')) hm
  obtain ⟨A, ha, hq, hn⟩ := FR.outer R (N-1) (fun i => by specialize hd i; omega) hne
  refine ⟨A, by omega, ?_, ?_, hn, ?_⟩
  · intro i
    have h := hq (ξ i) (hξ i)
    simpa [he] using h
  · intro z hz
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hq z hz, one_pow]
    exact hu z hz
  · apply hm.trans_eq
    simp_rw [hq (e _) (norm_e _)]
    rw [integral_finset_sum _ fun i _ => circle_sq_int (R i)]
    apply sum_congr rfl
    intro i _
    simpa using (parseval (R i) (hd i) 1).symm

private theorem radial {N : ℕ} (A : ℂ[X]) (hd : A.natDegree < N)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    (hn : ∀ z : ℂ, ‖z‖ < 1 → A.eval z ≠ 0) :
    ∃ B : ℂ[X], B.natDegree < N ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖B.eval z‖ ≤ 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0) ∧ A.eval 0 = B.eval 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z - B.eval z‖ ≤ 1/(4*(N:ℝ))) := by
  let r : ℝ := 1 - 1 / (12 * (N:ℝ)^2)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hN' : (0 : ℝ) < N := by linarith
  have hr : 0 ≤ r := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hr' : r < 1 := sub_lt_self _ (by positivity)
  have hw (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(r:ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr hz) hr'
  refine ⟨A.comp (C (r:ℂ) * X), ?_, ?_, ?_, by simp [eval_comp], ?_⟩
  · apply lt_of_le_of_lt natDegree_comp_le
    have h : (C (r:ℂ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
    simpa using hd
  · intro z hz
    simp only [eval_comp, eval_mul, eval_C, eval_X]
    exact poly_disc A hu (hw z hz).le
  · intro z hz
    simp only [eval_comp, eval_mul, eval_C, eval_X]
    exact hn _ (hw z hz)
  · intro z hz
    simp only [eval_comp, eval_mul, eval_C, eval_X]
    apply (bernstein A hu hd hz (hw z hz).le).trans
    rw [show z - (r:ℂ) * z = (↑(1-r):ℂ) * z by push_cast; ring, norm_mul,
      Complex.norm_of_nonneg (sub_nonneg.mpr hr'.le)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sub_nonneg.mpr hr'.le) hz) (by positivity))
    unfold r
    rw [sub_sub_cancel]
    apply le_of_eq
    field_simp; ring

private theorem deficit {s N : ℕ} (hs : 0 < s) (hN : 0 < N)
    (A B : ℂ[X]) (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z‖ ≤ 1)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖B.eval z‖ ≤ 1)
    (hc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z - B.eval z‖ ≤ 1/(4*(N:ℝ)))
    (hm : 1 - (s:ℝ) / N ≤ ∫ x, ‖A.eval (e x)‖^2 ∂μ) :
    (∫ x, 1 - ‖B.eval (e x)‖^2 ∂μ) ≤ 2*(s:ℝ)/N := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hp (x : ℝ) : 1 - ‖B.eval (e x)‖^2 ≤ (1 + (s:ℝ)/N) - ‖A.eval (e x)‖^2 := by
    have hz := (norm_e x).le
    have hu := (norm_sub_norm_le (A.eval (e x)) (B.eval (e x))).trans (hc _ hz)
    have hv := add_le_add (ha _ hz) (hb _ hz)
    have hw := mul_le_mul hu hv (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    have hsn : 1 / (4*(N:ℝ)) * (1+1) ≤ (s:ℝ) / N := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0:ℝ) < N by positivity]
    linarith [hw.trans hsn]
  apply (integral_mono ((integrable_const (1:ℝ)).sub (circle_sq_int B))
    ((integrable_const _).sub (circle_sq_int A)) hp).trans
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) (circle_sq_int A), integral_const]
  simp
  rw [mul_div_assoc]
  linarith

theorem firstPoly {s N : ℕ} (hs : 0 < s) (hN : 100*s ≤ N)
    (ξ : Fin s → ℂ) (hξ : ∀ i, ‖ξ i‖ = 1) :
    ∃ A B : ℂ[X], A.natDegree < N ∧ B.natDegree < N ∧
      (∀ i, A.eval (ξ i) = 0) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z‖ ≤ 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖B.eval z‖ ≤ 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0) ∧ A.eval 0 = B.eval 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z - B.eval z‖ ≤ 1/(4*(N:ℝ))) ∧
      (∫ x, 1 - ‖B.eval (e x)‖^2 ∂μ) ≤ 2*(s:ℝ)/N := by
  obtain ⟨A,hd,hz,hu,hn,hm⟩ := outer_leverage (show s < N by omega) ξ hξ
  obtain ⟨B,he,hb,hbn,h0,hc⟩ := radial A hd hu hn
  have ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z‖ ≤ 1 := fun _ => poly_disc A hu
  exact ⟨A, B, hd, he, hz, ha, hb, hbn, h0, hc, deficit hs (by omega) A B ha hb hc hm⟩

end Circ
#print axioms Circ.firstPoly
