import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

noncomputable section
open MeasureTheory Set
open scoped Real
namespace EPeak
set_option maxHeartbeats 500000

/-- Unnormalized Lebesgue Lᵖ norm on [0,1]. Used only with positive real p. -/
def lp (p : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ t in (0:ℝ)..1, ‖f t‖ ^ p) ^ (1 / p)

lemma lp_nonneg (p : ℝ) (f : ℝ → ℂ) : 0 ≤ lp p f := by
  apply Real.rpow_nonneg
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- The analytic hypothesis from the polynomial construction, for a single f. -/
def Weighted (s : ℕ) (C : ℝ) (f : ℝ → ℂ) : Prop :=
  ‖f 0‖^2 ≤ C * s * ∫ t in (0:ℝ)..1, ‖f t‖^2 / ((s:ℝ)⁻¹ + Real.sqrt t)

def W (s t : ℝ) := (s⁻¹ + Real.sqrt t)⁻¹

lemma Wcont {s : ℝ} (hs : 0 < s) : Continuous (W s) := by
  exact (continuous_const.add Real.continuous_sqrt).inv₀
    (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (inv_pos.mpr hs) (Real.sqrt_nonneg _)))

lemma Wnonneg {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ W s t := by
  unfold W; positivity

def J (s a : ℝ) := ∫ x in ((s⁻¹)^2).. ((s⁻¹)^2 + 1), x ^ (-(a/2))

lemma Jnonneg {s : ℝ} (_hs : 0 < s) (a : ℝ) : 0 ≤ J s a :=
  intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => Real.rpow_nonneg (le_trans (sq_nonneg _) hx.1) _)

lemma weight_power {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    (∫ t in (0:ℝ)..1, W s t ^ a) ≤ J s a := by
  have hf := ((Wcont hs).rpow_const (p := a) (fun _ => .inr ha.le)).intervalIntegrable
    (μ := volume) 0 1
  have hg : ContinuousOn (fun t : ℝ => ((s⁻¹)^2 + t) ^ (-(a/2))) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.add continuousOn_id).rpow_const
      (fun t ht => .inl (ne_of_gt (add_pos_of_pos_of_nonneg (by positivity) ht.1)))
  have h := intervalIntegral.integral_mono_on zero_le_one hf hg.intervalIntegrable
    (fun t ht => by
      have h0 : 0 ≤ t := ht.1
      have hle : √((s⁻¹)^2+t) ≤ s⁻¹ + √t := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨by positivity, by nlinarith [Real.sq_sqrt h0, mul_nonneg (inv_nonneg.mpr hs.le) (Real.sqrt_nonneg t)]⟩
      rw [W, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_div_two_eq_sqrt a (by positivity)]
      exact (inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) hle ha.le)))
  unfold J
  rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => t ^ (-(a/2))) (s⁻¹^2),
      add_zero] at h
  exact h

lemma memLp01 {v : ℝ → ℝ} (hv : Continuous v) (p : ℝ) :
    MemLp v (ENNReal.ofReal p) (volume.restrict (Ioc (0:ℝ) 1)) := by
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hv.continuousOn
  apply MemLp.of_bound hv.aestronglyMeasurable c
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun x hx =>
    hc x (Ioc_subset_Icc_self hx))


lemma weighted_holder {s a p : ℝ} (hs : 0 < s) (ha : 0 < a)
    (h : Real.HolderConjugate (p / 2) a) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, ‖f t‖^2 / (s⁻¹ + Real.sqrt t)) ≤
    (lp p f)^2 * (J s a)^(1/a) := by
  have h0 : ∀ t, 0 ≤ ‖f t‖^2 := fun _ => sq_nonneg _
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg h
    (Filter.Eventually.of_forall h0) (Filter.Eventually.of_forall (Wnonneg hs))
    (memLp01 (hf.norm.pow 2) _) (memLp01 (Wcont hs) _)
  have h2 : ∀ t, (‖f t‖ ^ 2) ^ (p / 2) = ‖f t‖ ^ p := by
    intro t
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num; ring_nf
  simp only [h2, ← intervalIntegral.integral_of_le zero_le_one] at h1
  have h3 : 0 ≤ ∫ t in (0:ℝ)..1, ‖f t‖ ^ p :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  simp only [div_eq_mul_inv] at h1 ⊢
  refine h1.trans ?_
  unfold lp
  rw [← Real.rpow_mul_natCast h3]
  have hh : (1:ℝ) * (p*2⁻¹)⁻¹ = 1 / p * (↑(2:ℕ) : ℝ) := by
    push_cast; simp [div_eq_mul_inv, mul_comm]
  rw [hh]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ (weight_power hs ha) (by positivity))
    (by positivity)
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun t => Real.rpow_nonneg (Wnonneg hs t) _)


lemma Jformula {s a : ℝ} (hs : 0 < s) (ha : a ≠ 2) :
    J s a = ((((s⁻¹)^2+1) ^ (1 - a/2)) - s ^ (a-2)) / (1 - a/2) := by
  unfold J
  rw [integral_rpow (Or.inr ⟨by intro hn; apply ha; linarith, not_mem_uIcc_of_lt
    (by positivity) (by positivity)⟩)]
  rw [show -(a/2)+1 = 1-a/2 by ring]
  have h : ((s⁻¹)^2) ^ (1-a/2) = s ^ (a-2) := by
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_neg_one, ← Real.rpow_mul hs.le]
    push_cast; congr 1; ring
  rw [h]

lemma Jsub {s a : ℝ} (hs : 0 < s) (ha : 2 < a) :
    J s a ≤ (a/2-1)⁻¹ * s^(a-2) := by
  rw [Jformula hs ha.ne', show 1-a/2 = -(a/2-1) by ring, div_neg, ←neg_div, neg_sub,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by positivity) _))
    (by linarith)

lemma Jsuper {s a : ℝ} (hs : 1 ≤ s) (ha : a < 2) (ha' : 0 < a) :
    J s a ≤ 2 / (1-a/2) := by
  have hs0 : 0 < s := by linarith
  have hs1 := inv_le_one_of_one_le₀ hs
  rw [Jformula hs0 ha.ne]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  refine (sub_le_self _ (Real.rpow_nonneg hs0.le _)).trans ?_
  refine (Real.rpow_le_self_of_one_le (by nlinarith [sq_nonneg s⁻¹]) (by linarith)).trans ?_
  nlinarith [inv_nonneg.mpr hs0.le]

lemma Jcrit {s : ℝ} (hs : 1 ≤ s) : J s 2 ≤ 2 * Real.log (2*s) := by
  have hs0 : 0 < s := by linarith
  unfold J
  simp only [div_self (two_ne_zero (α := ℝ)), Real.rpow_neg_one]
  rw [integral_inv_of_pos (by positivity) (by positivity)]
  have h : (s⁻¹ ^ 2 + 1) / s⁻¹ ^ 2 = 1 + s^2 := by field_simp
  rw [h]
  refine (Real.log_le_log (by positivity) (show 1+s^2 ≤ (2*s)^2 by nlinarith)).trans ?_
  rw [Real.log_pow]; norm_num


/-- The three sharp growth rates for endpoint evaluation. -/
def B (p s : ℝ) : ℝ :=
  if p < 4 then s ^ (2 / p)
  else if p = 4 then s ^ (1 / 2 : ℝ) * (Real.log (2 * s)) ^ (1 / 4 : ℝ)
  else s ^ (1 / 2 : ℝ)

lemma Bnonneg (p s : ℝ) (hs : 1 ≤ s) : 0 ≤ B p s := by
  have h := Real.log_nonneg (show 1 ≤ 2 * s by linarith)
  have : 0 < s := by linarith
  unfold B; split_ifs <;> positivity

lemma j_rate {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 1 ≤ s →
       s * (J s (p/(p-2))) ^ (1 / (p/(p-2))) ≤ K * B p s ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p-2 := by linarith
  have ha : 0 < p/(p-2) := by positivity
  rcases lt_trichotomy p 4 with h|h|h
  · have h2 : 2 < p/(p-2) := (lt_div_iff₀ hp2).mpr (by linarith)
    have hh : 0 < p/(p-2)/2 - 1 := by linarith
    refine ⟨(p/(p-2)/2 - 1)⁻¹ ^ (1 / (p/(p-2))), by positivity, fun s hs => ?_⟩
    have hs0 : 0 < s := by linarith
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Jnonneg hs0 _)
      (Jsub hs0 h2) (by positivity)) hs0.le).trans ?_
    rw [B, if_pos h, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hs0.le, ← Real.rpow_mul_natCast hs0.le]
    rw [mul_left_comm, show s * s ^ ((p / (p - 2) - 2) * (1 / (p / (p - 2)))) =
      s ^ (2 / p * (↑(2:ℕ) : ℝ)) by
      rw [show 2 / p * (↑(2:ℕ) : ℝ) = 1 + (p / (p - 2) - 2) * (1 / (p / (p - 2))) by
        push_cast; field_simp; ring, Real.rpow_add hs0, Real.rpow_one]]
  · subst p
    refine ⟨(2:ℝ) ^ (1/2:ℝ), by positivity, fun s hs => ?_⟩
    have hs0 : 0 < s := by linarith
    have hl := Real.log_nonneg (show 1 ≤ 2 * s by linarith)
    rw [show (4:ℝ)/(4-2) = 2 by norm_num]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Jnonneg hs0 _)
      (Jcrit hs) (by positivity)) hs0.le).trans ?_
    rw [B, if_neg (lt_irrefl _), if_pos rfl, mul_pow,
        ← Real.rpow_mul_natCast hs0.le, ← Real.rpow_mul_natCast hl,
        Real.mul_rpow (by positivity) hl]
    norm_num
    ring_nf; exact le_rfl
  · have h2 : p/(p-2) < 2 := (div_lt_iff₀ hp2).mpr (by linarith)
    have hh : 0 < 1-p/(p-2)/2 := by linarith
    refine ⟨(2/(1-p/(p-2)/2)) ^ (1 / (p/(p-2))), by positivity, fun s hs => ?_⟩
    have hs0 : 0 < s := by linarith
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Jnonneg hs0 _)
      (Jsuper hs h2 ha) (by positivity)) hs0.le).trans ?_
    rw [B, if_neg (not_lt_of_ge h.le), if_neg h.ne',
      ← Real.rpow_mul_natCast hs0.le]
    norm_num
    ring_nf; exact le_rfl


/-- The endpoint growth estimate including its fractional logarithmic loss,
for arbitrary continuous complex functions satisfying the displayed weight hypothesis. -/
theorem endpoint {p C : ℝ} (hp : 2 < p) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : ℕ) (_hs : 0 < s) (f : ℝ → ℂ),
      Continuous f → Weighted s C f → ‖f 0‖ ≤ D * B p s * lp p f := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p-2 := by linarith
  have ha : 0 < p/(p-2) := by positivity
  have hh : Real.HolderConjugate (p/2) (p/(p-2)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨by linarith, by field_simp⟩
  obtain ⟨K, hK, h⟩ := j_rate hp
  refine ⟨√(C*K), by positivity, fun s hs f hf hw => ?_⟩
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h1 := weighted_holder hs0 ha hh hf
  have h2 := h s hs1
  have h3 := (show ‖f 0‖^2 ≤ _ from hw).trans (mul_le_mul_of_nonneg_left h1
    (show 0 ≤ C * s by positivity))
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C * lp p f ^ 2 by positivity)
  have hB := Bnonneg p s hs1
  have hL := lp_nonneg p f
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact h3.trans (by linarith only [h4])

