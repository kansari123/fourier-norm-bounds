import EPeakMGF
noncomputable section
open MeasureTheory Real Finset Set
namespace EPeak

lemma directional {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ j < N, (∫ t in (0:ℝ)..1, g t * (atom j t - mv N t)) ≤ 0 := by
  have he (t : ℝ) : ∑ j ∈ range N, g t * (atom j t - mv N t) = 0 := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mv,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, sub_self, mul_zero]
  have hh : (∑ j ∈ range N, ∫ t in (0:ℝ)..1, g t * (atom j t - mv N t)) ≤
      ∑ _j ∈ range N, (0:ℝ) := by
    rw [← intervalIntegral.integral_finset_sum (fun j _ =>
      (hg.mul ((atom_cont j).sub (mv_cont _))).intervalIntegrable _ _)]
    simp [he]
  obtain ⟨j,hj,h⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.mpr hN.ne') hh
  exact ⟨j,mem_range.mp hj,h⟩

lemma improve {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 1 ≤ s)
    (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ j < N, (∫ t in (0:ℝ)..1, M (g t + (atom j t - mv N t)/(2*√s))) ≤
      Real.exp (1/s) * ∫ t in (0:ℝ)..1, M (g t) := by
  have hs0 : 0 < s := by linarith
  have hd : Continuous (fun t => dM (g t) / (2 * √s)) := by unfold dM; fun_prop
  obtain ⟨j,hj,h⟩ := directional hN _ hd
  refine ⟨j,hj,?_⟩
  have ht (t : ℝ) :
      M (g t + (atom j t - mv N t)/(2*√s)) ≤
      Real.exp (1/s) * M (g t) + dM (g t)/(2*√s) * (atom j t - mv N t) := by
    let z := (atom j t - mv N t)/(2*√s)
    have h1 : |z| ≤ 1/√s := by
      unfold z
      rw [abs_div, abs_of_pos (by positivity : 0 < 2*√s)]
      have h3 := (abs_sub (atom j t) (mv N t)).trans
        (add_le_add (show |atom j t| ≤ 1 from abs_cos_le_one _) (mv_bound N t))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h3 (sqrt_nonneg s)]
    have h2 : |z| ≤ 1 := by
      have hsq := Real.sqrt_le_sqrt hs
      rw [Real.sqrt_one] at hsq
      exact h1.trans (div_le_one_of_le₀ hsq (sqrt_nonneg s))
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, div_pow 1, one_pow, Real.sq_sqrt hs0.le] at h3
    have h4 : 0 ≤ M (g t) := by unfold M; positivity
    refine (Mbound (g t) z h2).trans ?_
    apply add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h3) h4)
    unfold z; apply le_of_eq; ring
  have hm : Continuous (fun t => M (g t)) := by unfold M; fun_prop
  have hf : Continuous (fun t => M (g t + (atom j t - mv N t)/(2*√s))) := by
    have := atom_cont j
    have := mv_cont N
    unfold M; fun_prop
  have H1 := ((continuous_const (y := Real.exp (1/s))).mul hm).intervalIntegrable (μ := volume) 0 1
  have H2 := (hd.mul ((atom_cont j).sub (mv_cont N))).intervalIntegrable (μ := volume) 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hf.intervalIntegrable (μ := volume) 0 1) (H1.add H2) (fun t _ => ht t)
  rw [intervalIntegral.integral_add H1 H2, intervalIntegral.integral_const_mul] at hmono
  exact hmono.trans (add_le_of_nonpos_right h)


lemma greedy {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 1 ≤ s)
    (m : ℕ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ EMulti.Wave (m*2) (fun t => f t) ∧
      (∀ t ∈ Icc 0 (1/(3*(N:ℝ))), (m:ℝ)/2 ≤ f t) ∧
      (∫ t in (0:ℝ)..1, M ((f t - m*mv N t)/(2*√s))) ≤
        Real.exp (m/s) * 2 := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0, continuous_const, ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩,
      by simp, ?_⟩
    simp [M]; norm_num
  | succ m ih =>
    obtain ⟨f,hf,hw,hpeak,hi⟩ := ih
    let g := fun t => (f t - m*mv N t)/(2*√s)
    have hg : Continuous g := by
      have := mv_cont N
      unfold g; fun_prop
    obtain ⟨j,hj,hj'⟩ := improve hN hs g hg
    refine ⟨fun t => f t + atom j t, hf.add (atom_cont j), ?_, ?_, ?_⟩
    · simp only [Nat.succ_mul, Complex.ofReal_add]
      exact wave_add hw (atom_packet j)
    · intro t ht
      have hjN : (j:ℝ) < (N:ℝ) := by exact_mod_cast hj
      have ht0 := ht.1
      have ht1 := (le_div_iff₀ (by positivity : 0 < 3 * (N:ℝ))).mp ht.2
      have hle : (j:ℝ)*π*t ≤ π/3 := by
        have hq : (j:ℝ)*t ≤ 1/3 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hq pi_pos.le]
      have hatom := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [pi_pos]) hle
      rw [cos_pi_div_three] at hatom
      simp only [Nat.cast_succ, atom]
      linarith [hpeak t ht]
    · have h1 := hj'.trans (mul_le_mul_of_nonneg_left hi (exp_pos _).le)
      have he (t : ℝ) : g t + (atom j t - mv N t)/(2*√s) =
          (f t + atom j t - (↑m+1)*mv N t)/(2*√s) := by unfold g; ring
      simp_rw [he] at h1
      rw [Nat.cast_succ, add_div, Real.exp_add]
      exact h1.trans_eq (by ring)

