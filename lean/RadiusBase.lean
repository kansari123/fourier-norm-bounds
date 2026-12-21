import Fejer
import Jensen
import TrError
import Poiss
import LocalBernstein

open Real MeasureTheory Set Polynomial
noncomputable section
namespace Circ

lemma poly_circle_lower {D : ℂ[X]} (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0) :
    Continuous (fun x => -2 * Real.log ‖D.eval (e x)‖) := by
  exact continuous_const.mul (((D.continuous.comp e_cont).norm).log
    (fun x => norm_ne_zero_iff.mpr (hz _ (norm_e x).le)))

lemma radial_poly_exp {D : ℂ[X]} (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    exp (-T (P r) (fun y => -2 * Real.log ‖D.eval (e y)‖) x) =
      ‖D.eval ((r:ℂ)*e x)‖ ^ 2 := by
  have h : ‖(r:ℂ)*e x‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_of_nonneg hr,norm_e,mul_one]
    exact hr'.le
  rw [T_mul,T,← log_poisson D hz hr hr' x,neg_mul,neg_neg,two_mul,Real.exp_add,←sq]
  rw [Real.exp_log (norm_pos_iff.mpr (hz _ h))]

lemma fejer_le_unit {N : ℕ} (hN : 0 < N) {G : ℝ → ℝ}
    (hG : Continuous G) (nG : ∀ x, 0 ≤ G x) (x : ℝ) :
    T (Φ N) (fun z => exp (-G z)) x ≤ 1 := by
  have h := T_mono (Φ_cont N) (Φ_nonneg N) (hG.neg.rexp) (g := fun _ => (1:ℝ))
    continuous_const (fun y => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nG _))) x
  exact h.trans_eq (T_const (Φ_int_sub hN) _ _)

lemma fejer_disc {N : ℕ} (hN : 0 < N) {D : ℂ[X]} {G : ℝ → ℝ}
    (hG : Continuous G) (nG : ∀ x, 0 ≤ G x)
    (hD : ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G z)) x)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖D.eval z‖ ≤ 1 := by
  refine poly_disc D ?_ hz
  intro w hw
  have he : e w.arg = w := by simpa [e,hw] using Complex.norm_mul_exp_arg_mul_I w
  have hh := fejer_le_unit hN hG nG w.arg
  rw [← hD, he] at hh
  nlinarith

lemma fejer_log {N : ℕ} (hN : 0 < N) {D : ℂ[X]} {G : ℝ → ℝ}
    (hG : Continuous G)
    (hD : ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G z)) x)
    (x : ℝ) : -2 * Real.log ‖D.eval (e x)‖ ≤ T (Φ N) G x := by
  have h := log_jensen (Φ_cont N) (Φ_nonneg N) (Φ_int_sub hN) hG x
  rw [← hD, Real.log_pow] at h
  push_cast at h
  linarith only [h]

lemma radial_D_lower {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hc : Continuous (P r)) (hn : ∀ x, 0 ≤ P r x)
    {D : ℂ[X]} (hzD : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0)
    {G : ℝ → ℝ} (hG : Continuous G)
    (hD : ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G z)) x)
    (x : ℝ) : exp (-T (P r) (T (Φ N) G) x) ≤ ‖D.eval ((r:ℂ)*e x)‖^2 := by
  rw [← radial_poly_exp hzD hr hr']
  exact Real.exp_le_exp.mpr (neg_le_neg (T_mono hc hn (poly_circle_lower hzD)
    (T_cont (Φ_cont N) hG) (fejer_log hN hG hD) x))

lemma radial_AB_error {N : ℕ} (hN : 0 < N) {a b d : ℂ} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hab : ‖a-b‖ ≤ 1/(4*(N:ℝ))) :
    ‖b‖^2 * ‖d‖^2 ≤ ‖a*d‖^2 + 1/(N:ℝ) := by
  have h : ‖b‖ - ‖a‖ ≤ 1/(4*(N:ℝ)) := by
    simpa [norm_sub_rev] using (norm_sub_norm_le b a).trans
      (show ‖b-a‖ ≤ 1/(4*(N:ℝ)) by rw [norm_sub_rev]; exact hab)
  have hh := mul_le_mul_of_nonneg_right h
    (show (0:ℝ) ≤ ‖b‖ + ‖a‖ by positivity)
  have h2 := mul_le_mul_of_nonneg_left (show ‖b‖ + ‖a‖ ≤ 4 by linarith)
    (show (0:ℝ) ≤ 1/(4*(N:ℝ)) by positivity)
  rw [show (1:ℝ)/(4*(N:ℝ))*4 = 1/N by ring] at h2
  have h3 : ‖b‖^2 - ‖a‖^2 ≤ 1/(N:ℝ) := by linarith only [hh,h2]
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖d‖)
  have h5 := mul_le_of_le_one_right (show (0:ℝ) ≤ 1/(N:ℝ) by positivity)
    (show ‖d‖^2 ≤ 1 by nlinarith [norm_nonneg d])
  rw [norm_mul,mul_pow]
  linarith only [h4,h5]


lemma radial_product_lower {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hc : Continuous (P r)) (hn : ∀ x, 0 ≤ P r x)
    {A B D : ℂ[X]} (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖B.eval z‖ ≤ 1)
    (hzB : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0)
    (hAB : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z - B.eval z‖ ≤ 1/(4*(N:ℝ)))
    (hzD : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0)
    {G : ℝ → ℝ} (hG : Continuous G) (nG : ∀ x, 0 ≤ G x)
    (hD : ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G z)) x)
    (x : ℝ) :
    exp (- T (P r) (fun y => -2 * Real.log ‖B.eval (e y)‖) x -
      T (P r) (T (Φ N) G) x) ≤ ‖(A*D).eval ((r:ℂ)*e x)‖^2 + 1/(N:ℝ) := by
  have h : ‖(r:ℂ)*e x‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_of_nonneg hr,norm_e,mul_one]
    exact hr'.le
  rw [sub_eq_add_neg, Real.exp_add,radial_poly_exp hzB hr hr',eval_mul]
  refine (mul_le_mul_of_nonneg_left (radial_D_lower hN hr hr' hc hn hzD hG hD x)
    (sq_nonneg _)).trans ?_
  exact radial_AB_error hN (poly_disc A hA h) (hB _ h) (fejer_disc hN hG nG hD h)
    (hAB _ h)

lemma boundary_product_upper {N : ℕ} {A D : ℂ[X]}
    (hA : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ 1)
    {G : ℝ → ℝ} (hD : ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G z)) x)
    (x : ℝ) :
    ‖(A*D).eval (e x)‖^2 ≤ T (Φ N) (fun z => exp (-G z)) x := by
  rw [← hD, eval_mul, norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (hA _ (norm_e x))) _

lemma radial_H_nonneg {B : ℂ[X]} (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖B.eval z‖ ≤ 1)
    (x : ℝ) : 0 ≤ -2 * Real.log ‖B.eval (e x)‖ :=
  mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos (norm_nonneg _) (hB _ (norm_e x).le))

lemma param_error_cont {K G : ℝ → ℝ} (hK : Continuous K) (hG : Continuous G) :
    Continuous (fun x => T K (fun y => (G y - G x)^2) x) :=
  T_cont_param (f := fun x y => (G y - G x)^2) hK (by unfold Function.uncurry; fun_prop)

end Circ
end
