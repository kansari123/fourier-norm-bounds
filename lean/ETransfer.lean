import EGrid

/-! The grid-to-interval inference. The existence of a family of weighted
annihilating polynomials is an explicit mathematical hypothesis. -/
namespace Weighted
open Finset Filter Topology
noncomputable section

def signal {s : ℕ} (a w : Fin s → ℂ) (x : ℝ) :=
  ∑ k, a k * Complex.exp ((x:ℂ) * w k)

def weight (s : ℕ) (t : ℝ) := (s:ℝ)⁻¹ + Real.sqrt t

lemma wpos {s : ℕ} (hs : 0 < s) (t : ℝ) : 0 < weight s t := by
  unfold weight
  positivity

def Certificate (s : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ ξ : Fin s → ℂ, (∀ i, ‖ξ i‖ = 1) →
    ∃ d : ℕ → ℂ,
      (∀ i, ∑ j ∈ range (2*N+1), d j * (ξ i)^j = 0) ∧
      (1:ℝ) / 2 ≤ ‖d 0‖ ∧
      (∑ j ∈ (range (2*N+1)).erase 0, weight s (j / ((2*N : ℕ):ℝ)) * ‖d j‖^2) ≤ C*s/((2*N : ℕ):ℝ)

lemma weightedCS (T : Finset ℕ) (d y : ℕ → ℂ) (v : ℕ → ℝ)
    (hv : ∀ j, 0 < v j) :
    ‖∑ j ∈ T, d j * y j‖^2 ≤
      (∑ j ∈ T, v j * ‖d j‖^2) * (∑ j ∈ T, ‖y j‖^2 / v j) := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  let x j := Real.sqrt (v j) * ‖d j‖
  let z j := ‖y j‖ / Real.sqrt (v j)
  have hh (j) : ‖d j * y j‖ = x j * z j := by
    have h := (Real.sqrt_pos.2 (hv j)).ne'
    unfold x z
    rw [norm_mul]
    field_simp
    ring
  simp_rw [hh]
  refine (sum_mul_sq_le_sq_mul_sq T x z).trans_eq ?_
  simp only [x, z, mul_pow, div_pow, Real.sq_sqrt (hv _).le]

lemma vanishes {s n : ℕ} (a w : Fin s → ℂ) (d : ℕ → ℂ)
    (hz : ∀ i, ∑ j ∈ range (n+1), d j * Complex.exp (w i / (n:ℂ))^j = 0) :
    (∑ j ∈ range (n+1), d j * signal a w (j/(n:ℝ))) = 0 := by
  unfold signal
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  conv_rhs => rw [← mul_zero (a i), ← hz i, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [show (j:ℂ)/(n:ℂ)*w i = (j:ℂ)*(w i / (n:ℂ)) by ring]
  ring

lemma grid_ineq {s n : ℕ} (hs : 0<s) {C : ℝ} (hc : 0<C)
    (f : ℝ → ℂ) (d : ℕ → ℂ)
    (hz : (∑ j ∈ range (n+1), d j * f (j/(n:ℝ))) = 0)
    (hd0 : (1:ℝ)/2 ≤ ‖d 0‖)
    (hd : (∑ j ∈ (range (n+1)).erase 0, weight s (j / (n:ℝ)) * ‖d j‖^2) ≤ C*s/n) :
    ‖f 0‖^2 ≤ 4*C*s*((∑ j ∈ range (n+1), ‖f (j/(n:ℝ))‖^2 / weight s (j/(n:ℝ))) / (n:ℝ)) := by
  let T := (range (n+1)).erase 0
  let v j := weight s ((j:ℕ)/(n:ℝ))
  let y j := f ((j:ℕ)/(n:ℝ))
  have he : (∑ j ∈ T, d j * y j) = -(d 0 * f 0) := by
    rw [eq_neg_iff_add_eq_zero]
    have h := Finset.sum_erase_add _ (fun j => d j * y j) (show 0 ∈ range (n+1) by simp)
    have h0 : y 0 = f 0 := by simp [y]
    simp only [h0] at h
    exact h.trans hz
  have h := weightedCS T d y v (fun j => wpos hs _)
  rw [he, norm_neg, norm_mul, mul_pow] at h
  have hv (j) : 0 ≤ ‖y j‖^2 / v j := div_nonneg (sq_nonneg _) (wpos hs _).le
  have h2 := h.trans (mul_le_mul hd
    (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset 0 (range (n+1)))
      (fun j _ _ => hv j)) (sum_nonneg fun j _ => hv j)
    (by positivity : (0:ℝ) ≤ C*s/n))
  have h3 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hd0 2)
    (sq_nonneg ‖f 0‖)).trans h2
  calc
    ‖f 0‖^2 ≤ 4 * (C*s/n * (∑ j ∈ range (n+1), ‖y j‖^2 / v j)) := by linarith only [h3]
    _ = _ := by dsimp only [v, y]; ring

theorem endpoint_bound {s : ℕ} (hs : 0<s) {C : ℝ} (hc : 0<C)
    (polys : Certificate s C) (a w : Fin s → ℂ) (hw : ∀ i, (w i).re = 0) :
    ‖signal a w 0‖^2 ≤ 4*C*s * ∫ t in (0:ℝ)..1, ‖signal a w t‖^2 / weight s t := by
  have hd : Continuous (fun x => ‖signal a w x‖^2 / weight s x) := by
    apply Continuous.div
    · unfold signal; fun_prop
    · unfold weight; fun_prop
    · exact fun x => (wpos hs _).ne'
  have ht : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by dsimp; omega) tendsto_id
  apply ge_of_tendsto (((Sharp.grid_limit _ hd).comp ht).const_mul (4*C*s))
  filter_upwards [polys] with N hN
  let n := 2*N
  have hξ (i : Fin s) : ‖Complex.exp (w i / (n:ℂ))‖ = 1 := by
    rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re, hw, zero_div, Real.exp_zero]
  obtain ⟨d,hz,h0,hd⟩ := hN _ hξ
  exact grid_ineq hs hc (signal a w) d (vanishes a w d hz) h0 hd

#print axioms endpoint_bound
end
end Weighted
