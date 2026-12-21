import ArcSum
import MomentShift
import CircBounds
import RadiusBound
import TrErrorMass

/-! The pointwise variance estimate uses two finite polynomials. The
general bound for the two convolutions and the estimate for the clipped
logarithm together replace the harmonic-conjugate argument. -/

open Real MeasureTheory Set Polynomial Finset
noncomputable section
namespace Circ
lemma normalize_variance {s N : ℕ} (hs : 0<s) (hn : 0<N) {h : ℝ}
    (hh : 1/N < h) {d w r l a u : ℝ}
    (hd : d ≤ 1/N + 2*w + 8*u)
    (hw : w ≤ r + 1000000*l + 1000000*h*√h*a)
    (hr : r ≤ 16*(s:ℝ)/N) (hl : l ≤ 128*(s:ℝ)/N) :
    d/(h*√h) ≤ 300000000*(s:ℝ)/N*Damp.cap (1/N) h + 2000000*a + 8*u/(h*√h) := by
  have hn' : 0 < (N:ℝ) := by positivity
  have hp : 0 < h := lt_trans (by positivity) hh
  have hb : 1/(N:ℝ) ≤ (s:ℝ)/N := div_le_div_of_nonneg_right (by exact_mod_cast hs) hn'.le
  unfold Damp.cap
  rw [min_eq_left ((one_le_div (by positivity : 0 < 1/(N:ℝ))).mpr hh.le)]
  have hb' : d ≤ 300000000*(s:ℝ)/N + 2000000*a*(h*√h) + 8*u := by
    simp only [div_eq_mul_inv] at hd hr hl hb ⊢
    linarith only [hw,hd,hr,hl,hb,show 0 < (s:ℝ)*(N:ℝ)⁻¹ by positivity]
  exact (div_le_div_of_nonneg_right hb' (by positivity : 0 ≤ h*√h)).trans_eq
    (by field_simp; ring)

set_option maxHeartbeats 1000000 in
theorem angular_proof {s N m : ℕ} [NeZero m] (hs : 0<s) (hn : 0<N)
    {A B D : ℂ[X]} (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z‖ ≤ 1)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖B.eval z‖ ≤ 1)
    (hzB : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0)
    (hAB : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z - B.eval z‖ ≤ 1/(4*(N:ℝ)))
    (hzD : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0)
    (hd : (A*D).natDegree < 2*N+1)
    {U c L : Fin m → ℝ} {R : ℝ → ℝ}
    (hL : ∀ i, 1/(16*(N:ℝ)) ≤ L i)
    (hl : (∑ i, L i) ≤ 128*(s:ℝ)/N) (hU : ∀ i, 0 < U i)
    (hm : ∀ i, (∫ y in Icc (c i-L i) (c i+L i), -2*Real.log ‖B.eval (e y)‖ ∂μ) ≤ U i)
    (hR : Continuous R) (hR0 : ∀ x, 0 ≤ R x) (hr : (∫ x, R x ∂μ) ≤ 16*(s:ℝ)/N)
    (hc : ∀ x ∈ Icc (-π) π, -2*Real.log ‖B.eval (e x)‖ ≤ R x ∨
          ∃ i, x ∈ Icc (c i-L i) (c i+L i))
    (hD : ∀ x, ‖D.eval (e x)‖^2 = T (Φ N) (fun z => exp (-G U c (1/(N:ℝ)) z)) x)
    (h : ℝ) (hh : h ∈ Ioc (1/(N:ℝ)) 1) :
    Damp.moment N (A*D).coeff 2 h ≤ 300000000*(s:ℝ)/N * Damp.cap (1/N) h +
        2000000 * ∑ i, Damp.angular (U i) h +
        8 * (err (P (exp (-h))) (G U c (1/(N:ℝ))) + err (Φ N) (G U c (1/(N:ℝ)))) / (h*√h) := by
  have he : 0 < 1/(N:ℝ) := by positivity
  have hp := he.trans hh.1
  have hk := (exp_pos (-h)).le
  have hk' : exp (-h) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hg := G_cont (c := c) hU he
  have ng := G_nn U c (1/(N:ℝ))
  have hj := radius_bound hn hk hk' (fun z hz => hA z hz.le) hB hzB hAB hzD hg ng hD
  let H := fun y => -2*Real.log ‖B.eval (e y)‖
  have hh1 : Continuous H := continuous_const.mul ((B.continuous.comp e_cont).norm.log
    (fun x => norm_ne_zero_iff.mpr (hzB _ (norm_e x).le)))
  have hnh : ∀ y, 0 ≤ H y := fun y => mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos (norm_nonneg _) (hB _ (norm_e y).le))
  have hdec (i : Fin m) (x : ℝ) : exp (-G U c (1/(N:ℝ)) x) ≤ (|x-c i|+16*L i)/U i := by
    refine (G_exp hU he x i).trans (div_le_div_of_nonneg_right ?_ (hU i).le)
    apply add_le_add le_rfl
    have heq : 1/(N:ℝ) = 16*(1/(16*(N:ℝ))) := by field_simp
    exact heq.trans_le (mul_le_mul_of_nonneg_left (hL i) (by norm_num))
  have hsum := arc_sum hh1 (P_cont hk hk') hg hR hnh (P_nonneg hk hk') ng hR0
    (P_per _) (G_periodic U c _) (P_int hk hk') (fun i => lt_of_lt_of_le (by positivity) (hL i))
    hU hp hm hc (P_perturb hp hh.2) hdec
  rw [moment_eq (A*D) hd]
  exact normalize_variance hs hn hh.1 hj hsum hr hl

end Circ
end
#print axioms Circ.angular_proof
