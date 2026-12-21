import EMultiSpike
noncomputable section
namespace EMulti
open Polynomial

def V : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, t => V j t + (2:ℝ)^j * ((B j).eval t)^2

theorem VC (j : ℕ) : Continuous (V j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    exact ih.add (continuous_const.mul ((polyCont (B j)).pow 2))

theorem Vle (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : V j t ≤ 2^j := by
  induction j with
  | zero => simp [V]
  | succ j ih =>
    have hb := pow_le_pow_left₀ (Bpos j t) (Ble j ht) 2
    rw [one_pow] at hb
    rw [V, pow_succ (2:ℝ) j]
    linarith only [ih,mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^j)]

theorem energy (j : ℕ) : (∫ t in (0:ℝ)..1, (V j t)^2) ≤ 12*j := by
  induction j with
  | zero => simp [V]
  | succ j ih =>
    let R := fun t => 3*((2:ℝ)^j)^2 * ((B j).eval t)^2
    have hc : Continuous R := continuous_const.mul ((polyCont (B j)).pow _)
    have hV := (VC j).pow 2
    have hr : (∫ t in (0:ℝ)..1, R t) ≤ 12 := by
      unfold R
      rw [intervalIntegral.integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (spike_mass j) (by positivity :
        0 ≤ 3*((2:ℝ)^j)^2)).trans
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      apply le_of_eq
      ring
    apply le_trans (b:=∫ t in (0:ℝ)..1, (V j t)^2 + R t)
    · apply intervalIntegral.integral_mono_on zero_le_one
        (((VC (j+1)).pow 2).intervalIntegrable _ _) ((hV.add hc).intervalIntegrable _ _)
      intro t ht
      have hp : 0 ≤ (2:ℝ)^j * ((B j).eval t)^2 := by positivity
      have hb := pow_le_pow_left₀ (Bpos j t) (Ble j ht) 2
      rw [one_pow] at hb
      have h1 := mul_le_mul_of_nonneg_right (Vle j ht) hp
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
        (by positivity : (0:ℝ) ≤ 2^j)) hp
      rw [V]
      unfold R
      linarith only [h1,h2]
    · rw [intervalIntegral.integral_add (hV.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
      push_cast
      linarith only [ih,hr]
end EMulti
