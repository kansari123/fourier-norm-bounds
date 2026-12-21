import PacketPath
import CarrierEnergy

namespace Packet
noncomputable section
open EMulti Finset
def total (J : ℕ) (t : ℝ) : ℂ := ↑(∑ j ∈ range J, (B j).eval t)

lemma total_cont (J : ℕ) : Continuous (total J) := by
  exact Complex.continuous_ofReal.comp (continuous_finset_sum _ fun j _ => polyCont (B j))

lemma total_bound (J : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖total J t‖ ≤ J := by
  unfold total
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun j _ => Bpos j t))]
  exact (sum_le_sum (s:=range J) (fun i _ => Ble i ht)).trans (by simp)

theorem pow_bound (x y : ℂ) : ‖x‖^4 ≤ 8 * ‖x-y‖^4 + 8 * ‖y‖^4 := by
  have h := norm_add_le (x-y) y
  rw [sub_add_cancel] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 4).trans
  generalize ‖x-y‖ = a
  generalize ‖y‖ = b
  have h1 : 0 ≤ (a-b)^2 * (6*(a+b)^2+(a-b)^2) := by positivity
  linarith only [h1]

theorem removeMean {J N : ℕ} (hJ : 0<J) (hN : 0<N) {g : ℝ → ℂ} (hg : Continuous g)
    (hm : (∫ t in (0:ℝ)..1, ‖g t - total J t * Carrier.μ N t‖^4) ≤
      2304 * (J:ℝ) / ((2:ℝ)^J)^2) :
    mass 4 g < 40000*(J:ℝ)/((2:ℝ)^J)^2 + 16*(J:ℝ)^4/N := by
  let b (t : ℝ) := total J t * Carrier.μ N t
  have hb : Continuous b := (total_cont J).mul (Carrier.μ_cont N)
  have ht (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : ‖b t‖^4 ≤ (J:ℝ)^4 * ‖Carrier.μ N t‖^2 := by
    unfold b
    rw [norm_mul,mul_pow]
    apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (total_bound J t h) 4) _ (by positivity) (by positivity)
    exact pow_le_pow_of_le_one (norm_nonneg _) (Carrier.μ_bound hN t) (by decide)
  have hi : (∫ t in (0:ℝ)..1, ‖g t‖^4) ≤
      ∫ t in (0:ℝ)..1, 8 * ‖g t - b t‖^4 + (8 * (J:ℝ)^4) * ‖Carrier.μ N t‖^2 := by
    apply intervalIntegral.integral_mono_on zero_le_one ((hg.norm.pow 4).intervalIntegrable ..)
      ((Continuous.add (continuous_const.mul ((hg.sub hb).norm.pow 4))
        (continuous_const.mul ((Carrier.μ_cont N).norm.pow 2))).intervalIntegrable ..)
    intro t h
    exact (pow_bound _ _).trans (by linarith only [ht t h])

  rw [intervalIntegral.integral_add
    ((continuous_const.mul ((hg.sub hb).norm.pow 4)).intervalIntegrable ..)
    ((continuous_const.mul ((Carrier.μ_cont N).norm.pow 2)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  have hp := mul_le_mul_of_nonneg_left (Carrier.μ_energy hN) (show 0 ≤ 8 * (J:ℝ)^4 by positivity)
  unfold b at hi
  have he : mass 4 g = ∫ t in (0:ℝ)..1, ‖g t‖^4 := by
    unfold mass
    norm_cast
  rw [he]
  refine hi.trans_lt (add_lt_add ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 8)).trans_lt ?_) (hp.trans_lt ?_))
  · rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
    linarith [show 0 < (J:ℝ) by positivity]
  · rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
    linarith [show 0 < (J:ℝ)^4 by positivity]

end
end Packet
