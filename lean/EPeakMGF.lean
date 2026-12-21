import EPeakNorm
import EMultiBase

noncomputable section
open Real Finset MeasureTheory
namespace EPeak

def atom (j : ℕ) (t : ℝ) := Real.cos ((j:ℝ)*π*t)
def mv (N : ℕ) (t : ℝ) := (N:ℝ)⁻¹ * ∑ j ∈ range N, atom j t

lemma atom_cont (j : ℕ) : Continuous (atom j) := by unfold atom; fun_prop

lemma mv_cont (N : ℕ) : Continuous (mv N) := by unfold mv atom; fun_prop

lemma mv_bound (N : ℕ) (t : ℝ) : |mv N t| ≤ 1 := by
  unfold mv
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)]
  have h : |∑ j ∈ range N, atom j t| ≤ ∑ _j ∈ range N, (1:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => abs_cos_le_one _))
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h
  rcases Nat.eq_zero_or_pos N with rfl|hN
  · simp
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq
    (inv_mul_cancel₀ (by positivity))

lemma atom_cross {j k : ℕ} (hne : j ≠ k) :
    (∫ t in (0:ℝ)..1, atom j t * atom k t) = 0 := by
  have h1 : ((j:ℤ)-(k:ℤ)) ≠ 0 := by omega
  have h2 : ((j:ℤ)+(k:ℤ)) ≠ 0 := by omega
  have base (u : ℤ) (hu : u ≠ 0) :
      (∫ t in (0:ℝ)..1, Real.cos ((u:ℝ)*π*t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos
      (by exact mul_ne_zero (by exact_mod_cast hu) pi_pos.ne' : (u:ℝ)*π ≠ 0)]
    rw [integral_cos, mul_one, mul_zero, sin_int_mul_pi, sin_zero, sub_zero, smul_zero]
  have he (t : ℝ) : atom j t * atom k t =
      (Real.cos ((↑((j:ℤ)-(k:ℤ)):ℝ)*π*t) + Real.cos ((↑((j:ℤ)+(k:ℤ)):ℝ)*π*t)) * 2⁻¹ := by
    unfold atom
    push_cast
    rw [sub_mul, sub_mul, add_mul (j:ℝ), add_mul ((j:ℝ)*π), cos_sub, cos_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), base _ h1, base _ h2]
  ring

lemma mv_square {N : ℕ} (hN : 0 < N) :
    (∫ t in (0:ℝ)..1, (mv N t)^2) ≤ (N:ℝ)⁻¹ := by
  have h : ∀ j k : ℕ, IntervalIntegrable (fun t => atom j t * atom k t) volume 0 1 :=
    fun j k => ((atom_cont j).mul (atom_cont k)).intervalIntegrable _ _
  have haux (j : ℕ) : (∫ t in (0:ℝ)..1, ∑ k ∈ range N, atom j t * atom k t) ≤ 1 := by
    rw [intervalIntegral.integral_finset_sum (fun k _ => h j k)]
    by_cases hj : j ∈ range N
    · rw [sum_eq_single_of_mem j hj (fun k _ hk => atom_cross hk.symm)]
      refine (intervalIntegral.integral_mono_on zero_le_one (h _ _)
        (intervalIntegrable_const (c := (1:ℝ))) ?_).trans (by simp)
      intro t _
      rw [← sq, ← sq_abs]
      exact (pow_le_pow_left₀ (by positivity) (abs_cos_le_one _) 2).trans (by norm_num)
    rw [sum_eq_zero (fun k hk => atom_cross (show j ≠ k by rintro rfl; contradiction))]
    norm_num
  have he (t : ℝ) : mv N t ^ 2 = ((N:ℝ)⁻¹)^2 * ∑ j ∈ range N, ∑ k ∈ range N, atom j t * atom k t := by
    rw [mv, mul_pow, sq (∑ j ∈ range N, atom j t), sum_mul]
    simp only [← mul_sum]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum
    (f := fun j t => ∑ k ∈ range N, atom j t * atom k t)
    (fun j _ => Continuous.intervalIntegrable (by unfold atom; fun_prop) _ _)]
  have h2 := sum_le_sum (s := range N) (fun j _ => haux j)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h2
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg (N:ℝ)⁻¹)).trans_eq (by field_simp; ring)


lemma atom_packet (j : ℕ) : EMulti.Wave 2 (fun t => atom j t) := by
  refine ⟨fun _ => 2⁻¹, ![(j:ℂ)*(π:ℂ)*Complex.I,-((j:ℂ)*(π:ℂ)*Complex.I)], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  intro t
  dsimp only
  rw [atom, Complex.ofReal_cos, Complex.cos, Fin.sum_univ_two]
  push_cast
  rw [show (j:ℂ) * π * t * Complex.I = (j:ℂ) * π * Complex.I * t by ring]
  simp only [neg_mul]
  ring_nf

lemma wave_add {n m : ℕ} {f g : ℝ → ℂ} (hf : EMulti.Wave n f) (hg : EMulti.Wave m g) :
    EMulti.Wave (n+m) (fun t => f t + g t) := by
  obtain ⟨a,w,hw,hf⟩ := hf
  obtain ⟨b,v,hv,hg⟩ := hg
  refine ⟨Fin.append a b, Fin.append w v, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa using hw i
    | right i => simpa using hv i
  intro t
  simp [hf,hg,Fin.sum_univ_add]

def M (x : ℝ) := Real.exp x + Real.exp (-x)
def dM (x : ℝ) := Real.exp x - Real.exp (-x)

lemma Mbound (x y : ℝ) (hy : |y| ≤ 1) :
    M (x+y) ≤ Real.exp (y^2) * M x + dM x * y := by
  have he (z : ℝ) (hz : |z| ≤ 1) : Real.exp z ≤ Real.exp (z^2) + z := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hz)).2,
      Real.add_one_le_exp (z^2)]
  have h1 := mul_le_mul_of_nonneg_left (he y hy) (exp_pos x).le
  have h2 := mul_le_mul_of_nonneg_left (he (-y) (by simpa)) (exp_pos (-x)).le
  rw [neg_sq] at h2
  unfold M dM
  rw [neg_add, exp_add, exp_add]
  linarith

