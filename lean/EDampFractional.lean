import EDampTrough

/-!
A bound on the H^(1/4) energy of the maximum of any finite number
of logarithmic troughs. We work on the line. For the angular bound on
[-π,π], 0 < h < π, repeat each center c ∈ [-π,π] at c ± 2π and c + 4π.
On that compact domain this gives precisely the circular distance.
-/

open Real MeasureTheory Set Filter
noncomputable section
namespace Damp

lemma even_envelope {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ => envelope t |x|) := by
  have ip : IntegrableOn (fun x : ℝ => envelope t |x|) (Ioi 0) := by
    apply (envelope_int ht).1.congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (show 0 < x from hx)]
  have ineg : IntegrableOn (fun x : ℝ => envelope t |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact integrableOn_Ici_iff_integrableOn_Ioi.mpr ip
  have := ineg.union ip
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma ae_ne_point (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  apply ae_iff.mpr
  simp

def inc (U eps h x : ℝ) := (trough U eps |x| - trough U eps |x+h|)^2

lemma inc_bound {U eps h : ℝ} (hU : 0 < U) (he : 0 < eps) (hh : 0 < h) :
    Integrable (inc U eps h) ∧ (∫ x, inc U eps h x) ≤ 512 * min h U := by
  let t := min h U
  have ht : 0 < t := lt_min hh hU
  let g (x : ℝ) := envelope t |x|
  have ig : Integrable g := even_envelope ht
  have hg : (∫ x, g x) ≤ 256 * t := by
    unfold g
    rw [integral_comp_abs]
    linarith [(envelope_int ht).2]
  have bound : ∀ᵐ x : ℝ ∂volume, inc U eps h x ≤ g x + g (x+h) := by
    filter_upwards [ae_ne_point 0, ae_ne_point (-h)] with x hx hy
    have hx0 := abs_pos.mpr hx
    have hy0 := abs_pos.mpr (show x+h ≠ 0 from fun hh0 => hy (by linarith))
    dsimp [inc, g, t]
    rcases le_total h U with h₀|h₀
    · rw [min_eq_left h₀]
      refine trough_difference hU he hx0 hy0 hh ?_
      apply (abs_abs_sub_abs_le_abs_sub _ _).trans
      simp [abs_of_pos hh]
    · rw [min_eq_right h₀]
      nlinarith [trough_far hU he hx0, trough_far hU he hy0,
        mul_nonneg (trough_nonneg U eps |x|) (trough_nonneg U eps |x+h|)]
  have him : Integrable (fun x => g x + g (x+h)) := ig.add (ig.comp_add_right h)
  have hi : Integrable (inc U eps h) := by
    refine him.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold inc trough
      fun_prop
    · filter_upwards [bound] with x hx
      rwa [Real.norm_of_nonneg (show 0 ≤ inc U eps h x from sq_nonneg _)]
  refine ⟨hi, (integral_mono_ae hi him bound).trans ?_⟩
  rw [integral_add ig (ig.comp_add_right h), integral_add_right_eq_self]
  change _ ≤ 512 * t
  linarith

/-- Full integrated energy of one logarithmic trough. -/
lemma one_trough {U eps : ℝ} (hU : 0 < U) (he : 0 < eps) :
    IntegrableOn (fun h => (∫ x, inc U eps h x) / (h * √h)) (Ioi 0) ∧
    (∫ h in Ioi 0, (∫ x, inc U eps h x) / (h * √h)) ≤ 2048 * √U := by
  have ig : IntegrableOn (fun h => 512 * U * cap U h) (Ioi 0) :=
    Integrable.const_mul (cap_int hU).1 _
  have hcmp : ∀ h > 0, (∫ x, inc U eps h x) / (h * √h) ≤ 512 * U * cap U h := by
    intro h hh
    unfold cap
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((inc_bound hU he hh).2.trans_eq ?_) (by positivity)
    rcases le_total h U with ha|ha
    · rw [min_eq_left ha, min_eq_right ((div_le_one hU).mpr ha)]
      field_simp; ring
    · rw [min_eq_right ha, min_eq_left ((one_le_div hU).mpr ha), mul_one]
  have ii : IntegrableOn (fun h => (∫ x, inc U eps h x) / (h * √h)) (Ioi 0) := by
    refine Integrable.mono' ig ?_ ?_
    · have hm : Measurable (Function.uncurry (inc U eps)) := by
        unfold Function.uncurry inc trough
        fun_prop
      have hi : Measurable (fun h => ∫ x, inc U eps h x) :=
        hm.stronglyMeasurable.integral_prod_right.measurable
      apply Measurable.aestronglyMeasurable
      exact hi.div (by fun_prop)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with h hh
      have hh' : 0 < h := hh
      have hn : 0 ≤ ∫ x, inc U eps h x := integral_nonneg (fun _ => sq_nonneg _)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hcmp _ hh
  refine ⟨ii,(setIntegral_mono_on ii ig measurableSet_Ioi hcmp).trans_eq ?_⟩
  rw [integral_const_mul, (cap_int hU).2]
  have hs := sqrt_pos.mpr hU
  field_simp
  nlinarith [Real.sq_sqrt hU.le]

end Damp
end
#print axioms Damp.one_trough

noncomputable section
namespace Damp

open Finset
variable {m : ℕ} [NeZero m]

/-- Maximum of logarithmic troughs at arbitrary centers. -/
def profile (U c : Fin m → ℝ) (eps x : ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => trough (U i) eps |x + c i|)

lemma profile_cont {U c : Fin m → ℝ} (hU : ∀ i, 0 < U i) {eps : ℝ} (he : 0 < eps) :
    Continuous (profile U c eps) := by
  refine Continuous.finset_sup'_apply (f := fun i x => trough (U i) eps |x+c i|)
    univ_nonempty ?_
  intro i _
  unfold trough
  refine continuous_const.max (Continuous.log ?_ ?_)
  · exact continuous_const.div (by fun_prop) (fun x => by positivity)
  · intro x
    have hi := hU i
    positivity

lemma square_sup_le (f g : Fin m → ℝ) :
    (univ.sup' univ_nonempty f - univ.sup' univ_nonempty g)^2 ≤
       ∑ i, (f i - g i)^2 := by
  obtain ⟨i,hi,hfi⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty f
  obtain ⟨j,hj,hgj⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty g
  rw [hfi, hgj]
  rcases le_total (g j) (f i) with h|h
  · have h' : g i ≤ g j := hgj ▸ le_sup' g hi
    apply le_trans _ (single_le_sum (f := fun k => (f k - g k)^2) (fun _ _ => sq_nonneg _) hi)
    exact (sq_le_sq₀ (sub_nonneg.mpr h) (sub_nonneg.mpr (h'.trans h))).mpr (by linarith)
  · have h' : f j ≤ f i := hfi ▸ le_sup' f hj
    apply le_trans _ (single_le_sum (f := fun k => (f k - g k)^2) (fun _ _ => sq_nonneg _) hj)
    dsimp only
    rw [sub_sq_comm (f i), sub_sq_comm (f j)]
    exact (sq_le_sq₀ (sub_nonneg.mpr h) (sub_nonneg.mpr (h'.trans h))).mpr (by linarith)

def diffSquare (U c : Fin m → ℝ) (eps h x : ℝ) :=
  (profile U c eps x - profile U c eps (x+h))^2

lemma diffSquare_meas {U c : Fin m → ℝ} (hU : ∀ i, 0 < U i) {eps : ℝ} (he : 0 < eps) :
    Measurable (Function.uncurry (diffSquare U c eps)) := by
  have hc := profile_cont (c := c) hU he
  exact ((hc.comp continuous_snd |>.sub (hc.comp (continuous_snd.add continuous_fst))).pow
    2).measurable

lemma diffSquare_int {U c : Fin m → ℝ} (hU : ∀ i, 0 < U i) {eps h : ℝ}
    (he : 0 < eps) (hh : 0 < h) :
    Integrable (diffSquare U c eps h) ∧
    (∫ x, diffSquare U c eps h x) ≤ ∑ i, ∫ x, inc (U i) eps h x := by
  let a (i : Fin m) (x : ℝ) := inc (U i) eps h (x + c i)
  have ha (i : Fin m) (_hi : i ∈ Finset.univ) : Integrable (a i) :=
    (inc_bound (hU i) he hh).1.comp_add_right (c i)
  have hc : ∀ x, diffSquare U c eps h x ≤ ∑ i, a i x := by
    intro x
    unfold diffSquare profile
    refine (square_sup_le _ _).trans_eq ?_
    refine sum_congr rfl ?_
    intro i _
    unfold a inc
    rw [show x+h+c i = x+c i+h by ring]
  have hs := integrable_finset_sum Finset.univ (f := a) ha
  have hi : Integrable (diffSquare U c eps h) := by
    apply hs.mono'
    · exact ((diffSquare_meas (c := c) hU he).comp
        (measurable_const (a := h) |>.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ diffSquare U c eps h x from sq_nonneg _)]
        exact hc x
  refine ⟨hi,(integral_mono hi hs hc).trans_eq ?_⟩
  rw [integral_finset_sum _ ha]
  exact sum_congr rfl (fun i _ => integral_add_right_eq_self (inc (U i) eps h) (c i))

/-- The full H^(1/4) seminorm estimate for the maximum of logarithmic
troughs, with no lower cutoff on translation size h. -/
theorem max_profile_energy {U c : Fin m → ℝ} (hU : ∀ i, 0 < U i) {eps : ℝ}
    (he : 0 < eps) :
    IntegrableOn (fun h => (∫ x, diffSquare U c eps h x) / (h*√h)) (Ioi 0) ∧
    (∫ h in Ioi 0, (∫ x, diffSquare U c eps h x) / (h*√h)) ≤ 2048 * ∑ i, √(U i) := by
  let a (i : Fin m) (h : ℝ) := (∫ x, inc (U i) eps h x) / (h*√h)
  have ha (i : Fin m) (_hi : i ∈ Finset.univ) : IntegrableOn (a i) (Ioi 0) :=
    (one_trough (hU i) he).1
  have hs := integrable_finset_sum univ (f := a) (μ := volume.restrict (Ioi 0)) ha
  have hcomp (h : ℝ) (hh : h ∈ Ioi (0:ℝ)) :
      (∫ x, diffSquare U c eps h x) / (h*√h) ≤ ∑ i, a i h := by
    unfold a
    rw [← Finset.sum_div]
    have hp : 0 < h := hh
    exact div_le_div_of_nonneg_right (diffSquare_int hU he hp).2 (by positivity)
  have hi : IntegrableOn (fun h => (∫ x, diffSquare U c eps h x) / (h*√h)) (Ioi 0) := by
    refine hs.mono' ?_ ?_
    · have hm : Measurable (fun h => ∫ x, diffSquare U c eps h x) :=
        (diffSquare_meas hU he).stronglyMeasurable.integral_prod_right.measurable
      exact (hm.div (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with h hh
      have hh' : 0 < h := hh
      have hn : 0 ≤ ∫ x, diffSquare U c eps h x := integral_nonneg (fun _ => sq_nonneg _)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hcomp _ hh
  refine ⟨hi, (setIntegral_mono_on hi hs measurableSet_Ioi hcomp).trans ?_⟩
  rw [integral_finset_sum _ (f := a) ha, Finset.mul_sum]
  exact sum_le_sum (fun i _ => (one_trough (hU i) he).2)

end Damp
end
#print axioms Damp.max_profile_energy
