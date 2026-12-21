import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
The scalar logarithm-removal argument for Lemma 2 of Fourier Questions.
We give an explicit 16√U bound, using one integrable majorant twice.
All integrals use Lebesgue measure. Integrability is proved separately to
rule out Lean's default value of zero for a non-integrable Bochner integral.
-/
open Real Set MeasureTheory
noncomputable section
namespace Damp

/-- min(1, x/t) x^(-3/2). -/
def cap (t x : ℝ) : ℝ := min 1 (x/t) / (x * √x)

lemma cap_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 < x) : 0 ≤ cap t x :=
  div_nonneg (le_min zero_le_one (div_nonneg hx.le ht.le)) (by positivity)

lemma cap_int {t : ℝ} (ht : 0 < t) :
    IntegrableOn (cap t) (Ioi 0) ∧ (∫ x in Ioi 0, cap t x) = 4 / √t := by
  have eq1 : EqOn (cap t) (fun x => (1 / t) * x ^ (-(1/2) : ℝ)) (Ioc 0 t) := by
    intro x hx
    obtain ⟨hx, hxt⟩ := hx
    dsimp [cap]
    rw [min_eq_right ((div_le_one ht).mpr hxt), Real.rpow_neg hx.le,
      ← Real.sqrt_eq_rpow]
    field_simp; ring
  have eq2 : EqOn (cap t) (fun x => x ^ (-(3/2) : ℝ)) (Ioi t) := by
    intro x hx
    have hx' : 0 < x := lt_trans ht hx
    dsimp [cap]
    rw [min_eq_left ((one_le_div ht).mpr (le_of_lt hx)), Real.rpow_neg hx'.le,
      show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hx',
      Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have h1 : IntegrableOn (cap t) (Ioc 0 t) := by
    have ir : IntegrableOn (fun x : ℝ => x ^ (-(1/2) : ℝ)) (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have iz : IntegrableOn (fun x : ℝ => (1/t) * x ^ (-(1/2) : ℝ)) (Ioc 0 t) :=
      Integrable.const_mul ir _
    exact iz.congr_fun eq1.symm measurableSet_Ioc
  have h2 : IntegrableOn (cap t) (Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(3/2:ℝ)) (by norm_num) ht).congr_fun
      eq2.symm measurableSet_Ioi
  have hdis : Disjoint (Ioc 0 t) (Ioi t) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
  rw [← Ioc_union_Ioi_eq_Ioi ht.le]
  refine ⟨h1.union h2, ?_⟩
  rw [setIntegral_union hdis measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Ioc eq1, setIntegral_congr_fun measurableSet_Ioi eq2,
    integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl (by norm_num)), integral_Ioi_rpow_of_lt (by norm_num) ht,
    show -(1/2:ℝ)+1 = 1/2 by norm_num, show -(3/2:ℝ)+1 = -(1/2) by norm_num,
    Real.zero_rpow (by norm_num), Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  have hs := Real.sqrt_pos.mpr ht
  field_simp
  nlinarith [Real.sq_sqrt ht.le]

/-- Truncated scalar Poisson majorant including h^(-3/2). -/
def radial (U d h : ℝ) : ℝ :=
  min 1 (h*U / (h^2+d^2)) / (h * √h)

lemma radial_nonneg {U d h : ℝ} (hU : 0 < U) (hh : 0 < h) :
    0 ≤ radial U d h := by
  unfold radial
  exact div_nonneg (le_min zero_le_one (by positivity)) (by positivity)

lemma radial_near {U d h : ℝ} (hU : 0 < U) (hd : 0 < d) (hh : 0 < h) :
    radial U d h ≤ cap (d^2/U) h := by
  unfold radial cap
  refine div_le_div_of_nonneg_right (min_le_min_left _ ?_) (by positivity)
  calc
    _ ≤ h*U/d^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _))
    _ = h / (d^2/U) := by field_simp

lemma radial_far {U d h : ℝ} (hU : 0 < U) (hd : 0 < d) (hh : 0 < h) :
    radial U d h ≤ (U/d) * cap d h := by
  unfold radial cap
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((min_le_right _ _).trans ?_) (by positivity)
  rcases le_total h d with he | he
  · rw [min_eq_right ((div_le_one hd).mpr he)]
    calc
      _ ≤ h*U/d^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_add_of_nonneg_left (sq_nonneg _))
      _ = _ := by field_simp; ring
  · rw [min_eq_left ((one_le_div hd).mpr he), mul_one]
    rw [div_le_div_iff₀ (by positivity) hd]
    calc
      _ = U*(h*d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hU.le

lemma radial_int {U d : ℝ} (hU : 0 < U) (hd : 0 < d) :
    IntegrableOn (radial U d) (Ioi 0) := by
  have ht : 0 < d^2/U := by positivity
  refine Integrable.mono' (cap_int ht).1 ?_ ?_
  · unfold radial
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with h hh
    rw [Real.norm_of_nonneg (radial_nonneg hU hh)]
    exact radial_near hU hd hh

/-- Use the near and far majorants simultaneously, with explicit constants. -/
theorem radial_estimate {U d : ℝ} (hU : 0 < U) (hd : 0 < d) :
    (∫ h in Ioi 0, radial U d h) ≤ min (4 * √U / d) (4 * U / (d * √d)) := by
  have h := radial_int hU hd
  apply le_min
  · have ht : 0 < d^2/U := by positivity
    calc
      _ ≤ ∫ x in Ioi 0, cap (d^2/U) x :=
        setIntegral_mono_on h (cap_int ht).1 measurableSet_Ioi (fun _ hh => radial_near hU hd hh)
      _ = _ := by rw [(cap_int ht).2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hd.le]; field_simp
  · have hi : IntegrableOn (fun h => (U/d) * cap d h) (Ioi 0) :=
      Integrable.const_mul (cap_int hd).1 _
    calc
      _ ≤ ∫ x in Ioi 0, (U/d) * cap d x :=
        setIntegral_mono_on h hi measurableSet_Ioi (fun _ hh => radial_far hU hd hh)
      _ = _ := by rw [integral_const_mul, (cap_int hd).2]; field_simp; ring

/-- Cost after the damping factor, at a fixed distance from the arc center. -/
def cost (U d : ℝ) : ℝ :=
  min 1 (√(d / U)) * (∫ h in Ioi 0, radial U d h)

lemma cost_nonneg {U d : ℝ} (hU : 0 < U) (_hd : 0 < d) : 0 ≤ cost U d := by
  have hn : 0 ≤ ∫ h in Ioi 0, radial U d h :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hh => radial_nonneg hU hh)
  exact mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) hn

lemma cost_control {U d : ℝ} (hU : 0 < U) (hd : 0 < d) :
    cost U d ≤ 4 * U * cap U d := by
  have hn : 0 ≤ ∫ h in Ioi 0, radial U d h :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hh => radial_nonneg hU hh)
  unfold cost cap
  have hh := radial_estimate hU hd
  rcases le_total d U with h | h
  · rw [min_eq_right ((div_le_one hU).mpr h)]
    calc
      _ ≤ √(d/U) * (4 * √U / d) :=
        mul_le_mul (min_le_right _ _) (le_trans hh (min_le_left _ _)) hn (by positivity)
      _ = _ := by
        rw [Real.sqrt_div hd.le]
        have hd' := Real.sqrt_pos.mpr hd
        have hU' := Real.sqrt_pos.mpr hU
        field_simp
        linear_combination 4 * √U * U * d * (Real.sq_sqrt hd.le)
  · rw [min_eq_left ((one_le_div hU).mpr h)]
    calc
      _ ≤ 1 * (4 * U / (d * √d)) :=
        mul_le_mul (min_le_left _ _) (le_trans hh (min_le_right _ _)) hn zero_le_one
      _ = _ := by ring

lemma cost_integrable {U : ℝ} (hU : 0 < U) :
    IntegrableOn (cost U) (Ioi 0) := by
  have hm : Measurable (Function.uncurry (radial U)) := by
    unfold Function.uncurry radial
    fun_prop
  have hmi : StronglyMeasurable (fun d => ∫ h in Ioi 0, radial U d h) :=
    hm.stronglyMeasurable.integral_prod_right
  have hdom : IntegrableOn (fun x => 4 * U * cap U x) (Ioi 0) :=
    Integrable.const_mul (cap_int hU).1 _
  refine Integrable.mono' hdom ?_ ?_
  · unfold cost
    exact (Measurable.mul (by fun_prop) hmi.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with d hd
    rw [Real.norm_of_nonneg (cost_nonneg hU hd)]
    exact cost_control hU hd

/-- The critical estimate. The constant 16 does not depend on any lower cutoff. -/
theorem log_free {U : ℝ} (hU : 0 < U) :
    (∫ d in Ioi (0 : ℝ), min 1 (√(d / U)) *
      (∫ h in Ioi (0 : ℝ), min 1 (h*U / (h^2+d^2)) / (h * √h))) ≤ 16 * √U := by
  have hdom : IntegrableOn (fun x => 4 * U * cap U x) (Ioi 0) :=
    Integrable.const_mul (cap_int hU).1 _
  change (∫ d in Ioi 0, cost U d) ≤ _
  calc
    _ ≤ ∫ d in Ioi 0, 4 * U * cap U d :=
      setIntegral_mono_on (cost_integrable hU) hdom measurableSet_Ioi
        (fun _ hd => cost_control hU hd)
    _ = _ := by
      rw [integral_const_mul, (cap_int hU).2]
      have hs := Real.sqrt_pos.mpr hU
      field_simp
      nlinarith [Real.sq_sqrt hU.le]

end Damp
end
#print axioms Damp.log_free
#print axioms Damp.cost_integrable
#print axioms Damp.radial_estimate
#print axioms Damp.radial_int
