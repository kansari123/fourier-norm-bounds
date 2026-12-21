import Mathlib.MeasureTheory.Covering.Vitali
import CircBasic

/-! A finite selection of disjoint open segments. Each endpoint x in the
compact set is paired with an auxiliary point y x. Enlarging the selected
segments about their auxiliary endpoints by a factor of three covers the set. -/
open Real MeasureTheory Set
noncomputable section
namespace Circ.Arc

def seg (x y : ℝ) := Ioo (min x y) (max x y)

lemma inside {x y z : ℝ} (h : z ∈ seg x y) :
    |x - z| < |x - y| ∧ |z - y| < |x - y| := by
  unfold seg at h
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h.1.le), abs_of_nonpos (sub_nonpos.mpr hxy),
        abs_of_nonpos (sub_nonpos.mpr h.2.le)]
    constructor <;> linarith [h.1, h.2]
  · rw [min_eq_right hyx, max_eq_left hyx] at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.2.le), abs_of_nonneg (sub_nonneg.mpr hyx),
        abs_of_nonneg (sub_nonneg.mpr h.1.le)]
    constructor <;> linarith [h.1, h.2]

lemma seg_subset {x y : ℝ} (hx : x ∈ Icc (-π) π) (hy : y ∈ Icc (-π) π) :
    seg x y ⊆ Ioc (-π) π := by
  intro z hz
  exact ⟨lt_of_le_of_lt (le_min hx.1 hy.1) hz.1, hz.2.le.trans (max_le hx.2 hy.2)⟩

lemma select {t : Set ℝ} (ht : IsCompact t) (hne : t.Nonempty)
    (y : ℝ → ℝ) (hp : ∀ x ∈ t, 0 < |x - y x|) (hb : ∀ x ∈ t, |x - y x| ≤ 2 * π) :
    ∃ (m : ℕ) (w : Fin m → ℝ), 0 < m ∧ (∀ i, w i ∈ t) ∧
       (∀ i j, i ≠ j → Disjoint (seg (w i) (y (w i))) (seg (w j) (y (w j)))) ∧
       ∀ x ∈ t, ∃ i, |x - y (w i)| ≤ 3 * |w i - y (w i)| := by
  classical
  let B := fun x => seg x (y x)
  let r := fun x => |x - y x|
  have hbne : ∀ x ∈ t, (B x).Nonempty := by
    intro x hx
    apply Set.nonempty_Ioo.mpr
    rw [← sub_pos, max_sub_min_eq_abs, abs_sub_comm]
    exact hp x hx
  obtain ⟨u, hu, hd, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    B t r (3/2) (by norm_num) (fun x hx => (hp x hx).le) (2*π) hb hbne
  let U := fun x => Metric.ball (y x) (3 * r x)
  have hcov : t ⊆ ⋃ x ∈ u, U x := by
    intro x hx
    obtain ⟨b, hbu, ⟨z,hzx,hzb⟩, hle⟩ := hcover x hx
    refine Set.mem_iUnion₂_of_mem hbu ?_
    rw [show U b = Metric.ball (y b) (3 * r b) from rfl, Metric.mem_ball]
    apply lt_of_le_of_lt (dist_triangle x z (y b))
    rw [Real.dist_eq, Real.dist_eq]
    have h₁ : |x - z| < r x := (inside hzx).1
    have h₂ : |z - y b| < r b := (inside hzb).2
    have hp' : 0 < r b := hp b (hu hbu)
    linarith
  obtain ⟨v,hvu,hfin,hvc⟩ := ht.elim_finite_subcover_image
    (c := U) (fun _ _ => Metric.isOpen_ball) hcov
  letI := hfin.fintype
  let e := (Fintype.equivFin v).symm
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨b,hb',_⟩ := mem_iUnion₂.mp (hvc hx₀)
  refine ⟨Fintype.card v, fun i => (e i).val,
    Fintype.card_pos_iff.mpr ⟨⟨b,hb'⟩⟩, fun i => hu (hvu (e i).property), ?_, ?_⟩
  · intro i j hij
    apply hd (hvu (e i).property) (hvu (e j).property)
    intro he
    exact hij (e.injective (Subtype.ext he))
  · intro x hx
    obtain ⟨b',hbv,hxb⟩ := mem_iUnion₂.mp (hvc hx)
    obtain ⟨i,hi⟩ := e.surjective ⟨b',hbv⟩
    refine ⟨i, ?_⟩
    simp only [hi]
    change dist x (y b') < 3 * |b' - y b'| at hxb
    rw [Real.dist_eq] at hxb
    exact hxb.le

lemma seg_volume (x y : ℝ) : volume.real (seg x y) = |x-y| := by
  rw [seg, volume_real_Ioo, max_sub_min_eq_abs, max_eq_left (abs_nonneg _), abs_sub_comm]

lemma budget {m : ℕ} (w c : Fin m → ℝ) (hw : ∀ i, w i ∈ Icc (-π) π)
    (hc : ∀ i, c i ∈ Icc (-π) π)
    (hd : ∀ i j, i ≠ j → Disjoint (seg (w i) (c i)) (seg (w j) (c j)))
    {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hbig : ∀ i, ∀ z ∈ seg (w i) (c i), 3/8 ≤ f z) :
    (∑ i, 3 * |w i - c i|) ≤ 8 * ∫ x in Ioc (-π) π, f x := by
  let B := fun i => seg (w i) (c i)
  have hmeas (i) : MeasurableSet (B i) := measurableSet_Ioo
  have hsub (i) : B i ⊆ Ioc (-π) π := seg_subset (hw i) (hc i)
  have hsub' : (⋃ i, B i) ⊆ Ioc (-π) π := iUnion_subset hsub
  have hint : IntegrableOn f (Ioc (-π) π) := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlow (i) : 3 * |w i - c i| ≤ 8 * ∫ z in B i, f z := by
    have hi : IntegrableOn (fun _ : ℝ => (3/8:ℝ)) (B i) :=
      continuous_const.integrableOn_Icc.mono_set ((hsub i).trans Ioc_subset_Icc_self)
    have hh := setIntegral_mono_on hi (hint.mono_set (hsub i)) (hmeas i) (hbig i)
    rw [setIntegral_const, smul_eq_mul, show volume.real (B i) = _ from seg_volume (w i) (c i)] at hh
    linarith
  calc
    _ ≤ ∑ i, 8 * ∫ z in B i, f z := Finset.sum_le_sum (fun i _ => hlow i)
    _ = 8 * ∫ x in (⋃ i, B i), f x := by
      rw [← Finset.mul_sum, integral_iUnion hmeas (fun i j h => hd i j h)
          (hint.mono_set hsub'), tsum_fintype]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 8)
      exact setIntegral_mono_set hint (Filter.Eventually.of_forall hn)
        (Filter.Eventually.of_forall (fun _ h => hsub' h))

end Circ.Arc
end
