import TrError
open Real MeasureTheory Set
noncomputable section
namespace Circ

/-- Radial integrability recorded independently of Lean's convention
for non-integrable Bochner integrals. -/
lemma err_integrable {K : ℝ → ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hk : Continuous (Function.uncurry fun h t => K (max a h) t))
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun h => err (K h) g / (h*√h)) (Ioc a 1) := by
  have hi : Continuous (fun h => err (K (max a h)) g) := by
    unfold err
    apply int_paramC
    unfold Function.uncurry
    simp_rw [int_eq]
    apply continuous_const.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun p : ℝ × ℝ => fun y => K (max a p.1) (p.2-y) * (g y-g p.2)^2)
    unfold Function.uncurry
    apply Continuous.mul
    · exact hk.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2-p.2)) by fun_prop)
    · fun_prop
  have hj : ContinuousOn (fun h => err (K (max a h)) g / (h*√h)) (Icc a 1) := by
    apply hi.continuousOn.div (by fun_prop)
    intro h hh
    have : 0 < h := ha.trans_le hh.1
    positivity
  exact ((hj.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
    (fun h hh => by rw [max_eq_right hh.1.le]) measurableSet_Ioc

theorem poisson_err_integrable {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun h => err (P (exp (-h))) g / (h*√h)) (Ioc a 1) := by
  apply err_integrable (K := fun h t => P (exp (-h)) t) ha _ hg
  unfold Function.uncurry P
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro p
  apply pow_ne_zero
  rw [norm_ne_zero_iff]
  apply sub_ne_zero.mpr
  intro h
  have h1 := congrArg norm h
  simp [norm_mul, Complex.norm_exp] at h1
  have ht : 0 < max a p.1 := ha.trans_le (le_max_left _ _)
  exact (ne_of_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))) h1.symm

#print axioms poisson_err_integrable
end Circ
end
