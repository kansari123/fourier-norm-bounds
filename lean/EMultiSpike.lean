import EMultiPhase
noncomputable section
namespace EMulti
open Polynomial
/-- Trigonometric double-angle iteration, starting at x = 1-t. -/
def T : ℕ → ℝ[X]
  | 0 => 1 - X
  | j+1 => C 2 * (T j)^2 - 1

/-- Normalized Fejér spike at 1-t, after a double-angle scaling. -/
def B : ℕ → ℝ[X]
  | 0 => 1
  | j+1 => B j * (T j)^2

theorem Tdeg (j : ℕ) : (T j).natDegree ≤ 2^j := by
  induction j with
  | zero =>
    rw [T]
    exact (natDegree_sub_le _ _).trans (by simp)
  | succ j ih =>
    rw [T, pow_succ (2:ℕ) j]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_C_mul_le _ _).trans
      apply natDegree_pow_le.trans
      omega
    · simp

theorem Bdeg (j : ℕ) : (B j).natDegree < 2*2^j := by
  induction j with
  | zero => simp [B]
  | succ j ih =>
    rw [B, pow_succ (2:ℕ) j]
    apply lt_of_le_of_lt natDegree_mul_le
    have h : (T j ^ 2).natDegree ≤ 2 * (T j).natDegree := natDegree_pow_le
    have h' := Tdeg j
    omega

theorem Tzero (j : ℕ) : (T j).eval 0 = 1 := by
  induction j with
  | zero => simp [T]
  | succ j ih => simp [T, ih]; norm_num

theorem Bzero (j : ℕ) : (B j).eval 0 = 1 := by
  induction j with
  | zero => simp [B]
  | succ j ih => simp [B, ih, Tzero]

theorem spike_id (j : ℕ) (t : ℝ) :
    ((2:ℝ)^j)^2 * (B j).eval t * t * (2-t) = 1 - ((T j).eval t)^2 := by
  induction j with
  | zero => simp [B, T]; ring
  | succ j ih =>
    simp only [B, T, eval_mul, eval_pow, eval_sub, eval_C, eval_one, pow_succ (2:ℝ) j]
    linear_combination 4 * ((T j).eval t)^2 * ih

theorem Bpos (j : ℕ) (t : ℝ) : 0 ≤ (B j).eval t := by
  induction j with
  | zero => simp [B]
  | succ j ih => simp only [B,eval_mul,eval_pow]; positivity

theorem Ble (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : (B j).eval t ≤ 1 := by
  have h2 : 0 ≤ 2 - t := by linarith [ht.2]
  induction j with
  | zero => simp [B]
  | succ j ih =>
    have h1 : ((T j).eval t)^2 ≤ 1 := by
      rw [← sub_nonneg, ← spike_id]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Bpos j t)) ht.1) h2
    rw [B,eval_mul,eval_pow]
    exact (mul_le_mul_of_nonneg_left h1 (Bpos j t)).trans (by simpa)

theorem Bscaled_le (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((2:ℝ)^j)^2 * (B j).eval t * t ≤ 1 := by
  have hpos := mul_nonneg (mul_nonneg (sq_nonneg (((2:ℝ)^j))) (Bpos j t)) ht.1
  calc
    _ ≤ _ * (2-t) := le_mul_of_one_le_right hpos (by linarith [ht.2])
    _ ≤ 1 := by rw [spike_id]; exact sub_le_self _ (sq_nonneg _)

theorem spike_mass (j : ℕ) :
    (∫ t in (0:ℝ)..1, ((B j).eval t)^2) ≤ 4 / ((2:ℝ)^j)^2 := by
  let q := ((2:ℝ)^j)^2
  have hq : 0 < q := by unfold q; positivity
  let f := fun t : ℝ => 4*t/(1+q*t)
  let g := fun t : ℝ => 4/(1+q*t)^2
  have hg : ContinuousOn g (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht
    have := ht.1
    positivity
  have hg' := hg.intervalIntegrable (μ:=MeasureTheory.volume)
  have hD (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have := ht.1
    have h := ((hasDerivAt_id' t).const_mul (4:ℝ)).div
      (((hasDerivAt_id' t).const_mul q).const_add 1) (by dsimp; positivity)
    convert h using 1
    unfold g
    ring
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hg'
  apply le_trans (b:=∫ t in (0:ℝ)..1, g t)
  · apply intervalIntegral.integral_mono_on zero_le_one
      (((polyCont (B j)).pow 2).intervalIntegrable _ _) hg'
    intro t ht
    unfold g
    have ht0 := ht.1
    have hx : (B j).eval t * (1+q*t) ≤ 2 := by
      dsimp only [q]
      linarith only [Bscaled_le j ht, Ble j ht]
    rw [le_div_iff₀ (by positivity), ← mul_pow]
    have hB := Bpos j t
    exact (pow_le_pow_left₀ (by positivity) hx 2).trans (by norm_num)
  · rw [hc]
    change f 1 - f 0 ≤ 4 / q
    simp only [f, mul_one, mul_zero, zero_div, sub_zero]
    exact div_le_div_of_nonneg_left (by norm_num) hq (by linarith)

end EMulti

