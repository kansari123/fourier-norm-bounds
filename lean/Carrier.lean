import CarrierEnergy

/-! A deterministic selection of a finite-frequency carrier that pays for one
centered packet out of the remaining pointwise variance budget. -/
noncomputable section
namespace Carrier
open MeasureTheory Finset EMulti
open scoped ComplexConjugate

private lemma scalar (x q r w b : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w) (hq : 0 ≤ q)
    (hqb : q ≤ 4*b^2) (hr : r^2 ≤ x*q) :
    Pot (x + q + 2*r) w ≤ Pot x (w + 8*b^2) + r*(4*x+12*w) := by
  have hq2 := pow_le_pow_left₀ hq hqb 2
  have hxq := mul_le_mul_of_nonneg_left hqb hx
  have hwq := mul_le_mul_of_nonneg_left hqb hw
  unfold Pot
  linarith only [hq2, hxq, hwq, hr, sq_nonneg (q-2*r), mul_nonneg hx (sq_nonneg b),
    mul_nonneg hw (sq_nonneg b), sq_nonneg (b^2)]

private def drift (a : ℂ) (b w : ℝ) : ℂ :=
  (↑(4*‖a‖^2 + 12*w:ℝ):ℂ) * ((b:ℂ) * conj a)

private lemma pointwise (a u : ℂ) (b w : ℝ) (hw : 0 ≤ w) (hu : ‖u‖ ≤ 2) :
    Pot (‖a + (b:ℂ)*u‖^2) w ≤ Pot (‖a‖^2) (w+8*b^2) + (drift a b w * u).re := by
  let v := (b:ℂ) * u
  have hv : ‖v‖^2 ≤ 4*b^2 := by
    rw [show v = (b:ℂ) * u by rfl, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hu2 : ‖u‖^2 ≤ 4 := by nlinarith [norm_nonneg u]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hu2 (sq_nonneg b)
  have hr : (v * conj a).re^2 ≤ ‖a‖^2 * ‖v‖^2 := by
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
    rw [norm_mul, Complex.norm_conj, mul_pow, mul_comm]
  have hd : (drift a b w * u).re = (v * conj a).re * (4*‖a‖^2 + 12*w) := by
    rw [show drift a b w * u = (v * conj a) * (↑(4*‖a‖^2+12*w:ℝ):ℂ) by
      unfold drift v; ring]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hd, add_comm a, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, add_comm (‖(b:ℂ) * u‖^2)]
  exact scalar _ _ _ _ _ (sq_nonneg _) hw (sq_nonneg _) hv hr

private lemma directional {N : ℕ} (hN : 0<N) (g : ℝ → ℂ) (hg : Continuous g) :
    ∃ j < N, (∫ t in (0:ℝ)..1, (g t * (z j t - μ N t)).re) ≤ 0 := by
  have he (t : ℝ) : ∑ j ∈ range N, (g t * (z j t - μ N t)).re = 0 := by
    rw [← Complex.re_sum, ← mul_sum, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, μ, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0),
      one_mul, sub_self, mul_zero, Complex.zero_re]
  have hint (j : ℕ) : IntervalIntegrable
      (fun t => (g t * (z j t - μ N t)).re) volume (0:ℝ) 1 :=
    (Complex.continuous_re.comp (hg.mul ((z_cont j).sub (μ_cont N)))).intervalIntegrable _ _
  have hh : (∑ j ∈ range N, ∫ t in (0:ℝ)..1, (g t * (z j t - μ N t)).re) ≤
      ∑ _j ∈ range N, (0:ℝ) := by
    rw [← intervalIntegral.integral_finset_sum (fun j _ => hint j)]
    simp_rw [he]
    simp
  obtain ⟨j,hj,h⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.mpr hN.ne') hh
  exact ⟨j,mem_range.mp hj,h⟩

theorem greedy {N : ℕ} (hN : 0<N) {f : ℝ → ℂ} {P W : ℝ → ℝ}
    (hf : Continuous f) (hp : Continuous P) (hw : Continuous W) (hw0 : ∀ t, 0 ≤ W t) :
    ∃ j < N, (∫ t in (0:ℝ)..1, EMulti.Pot (‖f t + ↑(P t) * (z j t - μ N t)‖^2) (W t)) ≤
      ∫ t in (0:ℝ)..1, EMulti.Pot (‖f t‖^2) (W t + 8*(P t)^2) := by
  let g t := drift (f t) (P t) (W t)
  have hg : Continuous g := by
    have hstar : Continuous (fun t => conj (f t)) := Complex.continuous_conj.comp hf
    unfold g drift; fun_prop
  obtain ⟨j,hj,h⟩ := directional hN g hg
  refine ⟨j,hj,?_⟩
  have h1 : Continuous (fun t => Pot (‖f t‖^2) (W t + 8*(P t)^2)) := by unfold Pot; fun_prop
  have h2 : Continuous (fun t => (g t * (z j t - μ N t)).re) :=
    Complex.continuous_re.comp (hg.mul ((z_cont j).sub (μ_cont N)))
  have h3 : Continuous (fun t => Pot (‖f t + ↑(P t) * (z j t - μ N t)‖^2) (W t)) := by
    have := z_cont j
    have := μ_cont N
    unfold Pot; fun_prop
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (h3.intervalIntegrable (μ := volume) 0 1) ((h1.add h2).intervalIntegrable _ _) (fun t _ =>
       pointwise (f t) (z j t - μ N t) (P t) (W t) (hw0 _) (by
         apply (norm_sub_le _ _).trans
         rw [z_norm]
         linarith [μ_bound hN t]))
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)] at hmono
  exact hmono.trans (add_le_of_nonpos_right h)

end Carrier
end
#print axioms Carrier.greedy
