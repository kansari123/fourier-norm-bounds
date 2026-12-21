import EDamp

/-! Comparison between the integrated Poisson variance of a finite Fourier
series and its squared homogeneous H^(1/4) energy. The cutoff domain is
exactly [1/N,1] and the maximum frequency is 2N, as in Lemma 2, Step 3. -/

open Real Set MeasureTheory
noncomputable section
namespace Damp

def screen (j h : ℝ) : ℝ := (1 - Real.exp (-(h*j))) / (h * √h)

lemma screen_nonneg {j h : ℝ} (hj : 0 ≤ j) (hh : 0 < h) :
    0 ≤ screen j h := by
  unfold screen
  refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

lemma screen_int {N : ℝ} (hN : 0 < N) (j : ℝ) :
    IntegrableOn (screen j) (Ioc (1/N) 1) := by
  have hc : ContinuousOn (screen j) (Icc (1/N) 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    have h : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    positivity
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma screen_upper {j N : ℝ} (hj : 0 < j) (hN : 0 < N) :
    (∫ h in Ioc (1/N) 1, screen j h) ≤ 4 * √j := by
  have ht : 0 < 1/j := by positivity
  have hsub : Ioc (1/N) 1 ⊆ Ioi (0:ℝ) := fun _ hh => lt_trans (by positivity) hh.1
  calc
    _ ≤ ∫ h in Ioc (1/N) 1, cap (1/j) h := by
      refine setIntegral_mono_on (screen_int hN _) ((cap_int ht).1.mono_set hsub)
        measurableSet_Ioc ?_
      intro h hh
      have hh' : 0 < h := hsub hh
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine le_min (sub_le_self _ (Real.exp_pos _).le) ?_
      rw [one_div, div_inv_eq_mul]
      linarith [Real.add_one_le_exp (-(h*j))]
    _ ≤ ∫ h in Ioi 0, cap (1/j) h := by
      refine setIntegral_mono_set (cap_int ht).1 ?_ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with x hx
      exact cap_nonneg ht hx
    _ = _ := by rw [(cap_int ht).2, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, div_inv_eq_mul]

lemma screen_lower {j N : ℝ} (hj : 1 ≤ j) (hN : 2 ≤ N) (hmax : j ≤ 2*N) :
    √j / 8 ≤ ∫ h in Ioc (1/N) 1, screen (2*j) h := by
  have hjp : 0 < j := by linarith
  have hNp : 0 < N := by linarith
  let a := max (1/N) (1/(2*j))
  have ha : 0 < a := by unfold a; positivity
  have hmin : 1/(2*j) ≤ a := le_max_right _ _
  have hmaxa : a ≤ 2/j := by
    refine max_le ((div_le_div_iff₀ hNp hjp).mpr (by linarith))
      ((div_le_div_iff₀ (by positivity) hjp).mpr (by linarith))
  have htwo : 2*a ≤ 1 := by
    have hu : a ≤ 1/2 := by
      refine max_le ((div_le_div_iff₀ hNp (by norm_num)).mpr (by linarith))
        ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
    linarith
  have hsub : Ioc a (2*a) ⊆ Ioc (1/N) 1 := Ioc_subset_Ioc (le_max_left _ _) htwo
  have hi := screen_int hNp (2*j)
  have hp : 0 < √(2*a) := by positivity
  have hja : √j * √(2*a) ≤ 2 := by
    rw [← Real.sqrt_mul hjp.le]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [(le_div_iff₀ hjp).mp hmaxa]⟩)
  have hlen : a ≤ 2*a := by linarith
  calc
    _ ≤ (1/2/(2*a * √(2*a))) * volume.real (Ioc a (2*a)) := by
      rw [Real.volume_real_Ioc_of_le hlen]
      have he : (1/2/(2*a * √(2*a))) * (2*a-a) = 1 / (4*√(2*a)) := by field_simp; ring
      rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ ≤ ∫ h in Ioc a (2*a), screen (2*j) h := by
      refine setIntegral_ge_of_const_le measurableSet_Ioc (by simp) ?_ (hi.mono_set hsub)
      intro h hh
      have hh' : 0 < h := ha.trans hh.1
      have he : Real.exp (-(h*(2*j))) ≤ 1/2 := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (h*(2*j)),
          (div_le_iff₀ (by positivity : 0 < 2*j)).mp (hmin.trans hh.1.le)]
      have hlo : (1:ℝ)/2 ≤ 1 - Real.exp (-(h*(2*j))) := by linarith
      exact div_le_div₀ (le_trans (by norm_num) hlo) hlo (by positivity)
        (mul_le_mul hh.2 (Real.sqrt_le_sqrt hh.2) (by positivity) (by positivity))
    _ ≤ ∫ h in Ioc (1/N) 1, screen (2*j) h := by
      refine setIntegral_mono_set hi ?_ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1/N) 1) measurableSet_Ioc] with x hx
      exact screen_nonneg (by positivity) (lt_trans (by positivity) hx.1)

/-- Explicit integrated variance for nonnegative Fourier energies b_j.
For speed, work with the mode energies rather than coefficients. -/
def poiss (N : ℕ) (b : ℕ → ℝ) (rate : ℝ) : ℝ :=
  ∫ h in Ioc (1/(N:ℝ)) 1, ∑ j ∈ Finset.range (2*N+1), b j * screen (rate*j) h

def energy (N : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2*N+1), √(j:ℝ) * b j

lemma poiss_eq {N : ℕ} (hN : 0 < N) (b : ℕ → ℝ) (rate : ℝ) :
    poiss N b rate = ∑ j ∈ Finset.range (2*N+1),
      b j * ∫ h in Ioc (1/(N:ℝ)) 1, screen (rate*j) h := by
  unfold poiss
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [integral_finset_sum _ (f := fun j h => b j * screen (rate * j) h)
    (fun j _ => Integrable.const_mul (screen_int hN' _) _)]
  simp only [integral_const_mul]

lemma poiss_lower {N : ℕ} (hN : 2 ≤ N) {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) :
    energy N b ≤ 8 * poiss N b 2 := by
  unfold energy
  rw [poiss_eq (by omega) b 2, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j hj
  by_cases hj0 : j = 0
  · simp [hj0, screen]
  · have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
    have hmax : (j:ℝ) ≤ 2 * N := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hi := screen_lower hj' (by exact_mod_cast hN : (2:ℝ) ≤ N) hmax
    linarith [mul_le_mul_of_nonneg_left hi (hb j)]

lemma poiss_upper {N : ℕ} (hN : 2 ≤ N) {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) :
    poiss N b 1 ≤ 4 * energy N b := by
  unfold energy
  rw [poiss_eq (by omega) b 1, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j _
  by_cases hj0 : j = 0
  · simp [hj0, screen]
  · rw [one_mul]
    have hi := screen_upper (by exact_mod_cast Nat.pos_of_ne_zero hj0 : 0 < (j:ℝ))
      (by exact_mod_cast (by omega : 0 < N) : 0 < (N:ℝ))
    linarith [mul_le_mul_of_nonneg_left hi (hb j)]

end Damp
end
#print axioms Damp.poiss_lower
#print axioms Damp.poiss_upper

namespace Damp
/-- Final summation for Step 3. The integrated Poisson variance inequality and
angular localization are inputs. The scalar integrals, all scales and all
dimensions are handled here. R is the combined residual, including the
cost on the central parts of the arcs, and C absorbs geometric constants. -/
theorem variance_to_energy {N m : ℕ} (hN : 2 ≤ N)
    (F D : ℕ → ℂ) (U : Fin m → ℝ) (hU : ∀ i, 0 < U i)
    (C R : ℝ) (hC : 0 ≤ C)
    (hV : poiss N (fun j => ‖F j‖^2) 2 ≤
      4 * poiss N (fun j => ‖D j‖^2) 1 + R +
      C * ∑ i, ∫ d in Ioi 0, cost (U i) d) :
    (∑ j ∈ Finset.range (2*N+1), √(j:ℝ) * ‖F j‖^2) ≤
      128 * (∑ j ∈ Finset.range (2*N+1), √(j:ℝ) * ‖D j‖^2) +
      8 * R + 128 * C * ∑ i, √(U i) := by
  have hF := poiss_lower hN (b := fun j => ‖F j‖^2) (fun j => sq_nonneg _)
  have hD := poiss_upper hN (b := fun j => ‖D j‖^2) (fun j => sq_nonneg _)
  have hcost : (∑ i, ∫ d in Ioi 0, cost (U i) d) ≤ 16 * ∑ i, √(U i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => log_free (hU i))
  unfold energy at hF hD
  linarith only [hF, hD, hV, mul_le_mul_of_nonneg_left hcost hC]

end Damp
#print axioms Damp.variance_to_energy
