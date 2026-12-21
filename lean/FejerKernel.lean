import CircDef
open Real MeasureTheory Finset Set
noncomputable section
namespace Circ

def Φ (N : ℕ) (t : ℝ) : ℝ := ‖∑ j ∈ range N, (e t)^j‖^2 / N

lemma Φ_nonneg (N : ℕ) (t : ℝ) : 0 ≤ Φ N t := by unfold Φ; positivity

lemma Φ_cont (N : ℕ) : Continuous (Φ N) := by unfold Φ e; fun_prop

lemma Φ_le_N {N : ℕ} (hN : 0 < N) (t : ℝ) : Φ N t ≤ N := by
  have he : ‖e t‖ = 1 := by simp [e,Complex.norm_exp]
  have h : ‖∑ j ∈ range N, (e t)^j‖ ≤ (N:ℝ) := by
    simpa [norm_pow, he] using norm_sum_le (range N) (fun j => (e t)^j)
  unfold Φ
  rw [div_le_iff₀ (by positivity), ← sq]
  exact pow_le_pow_left₀ (by positivity) h _

lemma chord_lower {t : ℝ} (ht : |t| ≤ π) : t^2 ≤ 4 * ‖e t - 1‖^2 := by
  have h := Real.cos_le_one_sub_mul_cos_sq ht
  have he : ‖e t‖ = 1 := by simp [e,Complex.norm_exp]
  have hc : (e t).re = Real.cos t := by simp [e, Complex.exp_re]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,he]
  simp only [Complex.normSq_one, map_one, mul_one, hc]
  have hp : 1/8 ≤ 2 / π ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg t)]

lemma Φ_le_min {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : |t| ≤ π) (ht0 : t ≠ 0) :
    Φ N t ≤ 100 * min (N:ℝ) (1/(N*t^2)) := by
  have he : ‖e t‖ = 1 := by simp [e,Complex.norm_exp]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100)]
  refine le_min ?_ ?_
  · linarith [Φ_le_N hN t]
  have h : ‖∑ j ∈ range N, (e t)^j‖ * ‖e t - 1‖ ≤ 2 := by
    rw [← norm_mul,geom_sum_mul]
    simpa [norm_pow, he,one_add_one_eq_two] using norm_sub_le ((e t)^N) 1
  have hk := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at hk
  have hh := mul_le_mul_of_nonneg_left (chord_lower ht)
    (sq_nonneg ‖∑ j ∈ range N, (e t)^j‖)
  unfold Φ
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < (N:ℝ) := by positivity
  rw [mul_left_comm, mul_comm (100 * 1 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith only [hh,hk]

end Circ
end
