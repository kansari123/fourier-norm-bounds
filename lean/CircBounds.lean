import CircKernel
open Real MeasureTheory Set
noncomputable section
namespace Circ
lemma P_perturb {h : ℝ} (hh : 0<h) (hle : h≤1) (w v : ℝ)
    (hw : |w| ≤ π) (hv : |v| ≤ |w|/4) :
    P (exp (-h)) (w+v) ≤ 512*h/(h^2+w^2) := by
  let r := exp (-h)
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hr2 : 1-r ≤ h := by unfold r; linarith [add_one_le_exp (-h)]
  have hr3 : h ≤ 2*(1-r) := by
    have q : (h+1)*r ≤ 1 := by
      unfold r
      rw [Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos h)]
      simpa using add_one_le_exp h
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hr1.le)]
  let δ := ‖1 - (r:ℂ)*e (w+v)‖
  have hd : 1-r ≤ δ := rad_pos hr.le hr1 _
  have hd' : 0 < δ := by linarith
  have hl : |w| ≤ 2 * ‖e w - 1‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow]; norm_num; exact chord_lower hw
  have hm : ‖e (w+v) - (r:ℂ)*e (w+v)‖ = 1-r := by
    rw [← one_sub_mul, norm_mul,norm_e,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]

  have hu : |w| ≤ 8*δ := by
    have ha := e_lip w (w+v)
    rw [show w-(w+v) = -v by ring, abs_neg] at ha
    have hb := norm_sub_le_norm_sub_add_norm_sub (e w) (e (w+v)) ((r:ℂ)*e (w+v))
    have hc := norm_sub_le_norm_sub_add_norm_sub (e w) ((r:ℂ)*e (w+v)) 1
    rw [norm_sub_rev ((r:ℂ)*e (w+v)) (1:ℂ)] at hc
    change _ ≤ _ + δ at hc
    linarith
  have hd2 : h^2+w^2 ≤ 68 * δ^2 := by
    have h1 := pow_le_pow_left₀ hh.le (show h ≤ 2*δ by linarith) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg w) hu 2
    rw [sq_abs] at h2
    nlinarith
  change (1-r^2)/δ^2 ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2*h) * (68*δ^2) := mul_le_mul (by nlinarith) hd2 (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg hh.le (sq_nonneg δ)]

lemma P_bound {h : ℝ} (hh : 0<h) (hle : h≤1) (t : ℝ) (ht : t ∈ Icc (-π) π) :
    P (exp (-h)) t ≤ 512*h/(h^2+t^2) := by
  simpa using P_perturb hh hle t 0 (abs_le.mpr ht)
    (by rw [abs_zero]; positivity)

lemma Φ_bound {N : ℕ} (hN : 0<N) (t : ℝ) (ht : t ∈ Icc (-π) π) :
    Φ N t ≤ 512*(1/(N:ℝ))/((1/(N:ℝ))^2+t^2) := by
  have hp : (0:ℝ)<N := by positivity
  rw [le_div_iff₀ (by positivity), mul_add]
  have a := mul_le_mul_of_nonneg_right (Φ_le_N hN t) (sq_nonneg (1/(N:ℝ)))
  rw [show (N:ℝ)*(1/N)^2 = 1/N by field_simp; ring] at a
  have b : Φ N t*t^2 ≤ 100*(1/N) := by
    by_cases hz : t=0
    · simp [hz]
    have hh := mul_le_mul_of_nonneg_right
      ((Φ_le_min hN (abs_le.mpr ht) hz).trans (mul_le_mul_of_nonneg_left
        (min_le_right _ _) (by norm_num))) (sq_nonneg t)
    exact hh.trans_eq (by field_simp; ring)
  linarith only [a,b,show 0 ≤ 1/(N:ℝ) by positivity]
end Circ
end
