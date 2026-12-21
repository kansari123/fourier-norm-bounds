import ArcCoverBase

/-! A short finite cover of the angular region where the amplitude is small.
Each selected interval has a center whose amplitude is at least 3/4. -/
open Real MeasureTheory Set
noncomputable section
namespace Circ

namespace Arc

lemma good {N s : ℕ} (hs : 1 ≤ s) (hN : 100*s ≤ N)
    {a : ℝ → ℝ} (ha : Continuous a) (ha₀ : ∀ x, 0 ≤ a x)
    (hm : (∫ x, 1 - (a x)^2 ∂μ) ≤ 2*(s:ℝ)/N) :
    (Icc (-π) π ∩ {x | 3/4 ≤ a x}).Nonempty := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hN' : 100*(s:ℝ) ≤ N := by exact_mod_cast hN
  by_contra hb
  have hl : (∫ _x : ℝ, (3/8:ℝ) ∂μ) ≤ ∫ x, 1 - (a x)^2 ∂μ := by
    apply integral_mono_ae (integrable_const _) (int_cont (by fun_prop))
    filter_upwards [Circ.ae] with x hx
    have hlx : a x < 3/4 := lt_of_not_ge (fun h => hb ⟨x, hx, h⟩)
    nlinarith [ha₀ x]
  simp [integral_const, Measure.real] at hl
  have hc := (le_div_iff₀ hn).mp (hl.trans hm)
  linarith

lemma int_bound {N s : ℕ} {f : ℝ → ℝ} (hN : 0 < N)
    (hf : (∫ x, f x ∂μ) ≤ 2*(s:ℝ)/N) :
    8 * (∫ x in Ioc (-π) π, f x) ≤ 128 * (s:ℝ) / N := by
  rw [int_eq, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    one_div, inv_mul_le_iff₀ (by positivity)] at hf
  calc
    _ ≤ 8 * (2 * π * (2*(s:ℝ)/N)) := by gcongr
    _ = 32 * π * s / (N : ℝ) := by ring
    _ ≤ 32 * 4 * s / (N : ℝ) := by gcongr; exact pi_lt_four.le
    _ = _ := by norm_num

end Arc

/-- Finite angular cover for a function of small integrated deficit.
No periodicity assumption is required for this choice of angular chart. -/
theorem arc_cover {N s : ℕ} (hs : 1 ≤ s) (hN : 100*s ≤ N)
    {a : ℝ → ℝ} (ha : Continuous a) (ha₀ : ∀ x, 0 ≤ a x) (ha₁ : ∀ x, a x ≤ 1)
    (hlip : ∀ x y, |a x - a y| ≤ 3*(N:ℝ)*|x-y|)
    (hm : (∫ x, 1 - (a x)^2 ∂μ) ≤ 2*(s:ℝ)/N) :
    ∃ (m : ℕ) (c L : Fin m → ℝ), 0 < m ∧ (∀ i, c i ∈ Icc (-π) π) ∧
      (∀ i, 1/2 ≤ a (c i)) ∧ (∀ i, 1/(16*(N:ℝ)) ≤ L i) ∧
      (∑ i, L i) ≤ 128*(s:ℝ)/N ∧
      ∀ x ∈ Icc (-π) π, a x ≤ 1/2 → ∃ i, |x-c i| ≤ L i := by
  classical
  let G := Icc (-π) π ∩ {x | 3/4 ≤ a x}
  let t := Icc (-π) π ∩ {x | a x ≤ 1/2}
  have hn : 0 < N := by omega
  have hn' : (0 : ℝ) < N := by positivity
  have hneG : G.Nonempty := Arc.good hs hN ha ha₀ hm
  by_cases ht : t.Nonempty
  · have hcG : IsCompact G := isCompact_Icc.inter_right (isClosed_le continuous_const ha)
    have hct : IsCompact t := isCompact_Icc.inter_right (isClosed_le ha continuous_const)
    have hmin (x : ℝ) : ∃ y ∈ G, IsMinOn (fun z => |x-z|) G y :=
      hcG.exists_isMinOn hneG (by fun_prop)
    choose y hy hminy using hmin
    have hlen (x : ℝ) (hx : x ∈ t) : 1/(16*(N:ℝ)) ≤ |x-y x| := by
      have hg : 3/4 ≤ a (y x) := (hy x).2
      have hb : a x ≤ 1/2 := hx.2
      have hp := (neg_le_abs (a x - a (y x))).trans (hlip x (y x))
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpos (x : ℝ) (hx : x ∈ t) : 0 < |x-y x| :=
      lt_of_lt_of_le (by positivity) (hlen x hx)
    have hbound (x : ℝ) (hx : x ∈ t) : |x-y x| ≤ 2*π := by
      have hyx := (hy x).1
      rw [abs_le]
      constructor <;> linarith [hx.1.1, hx.1.2, hyx.1, hyx.2]
    obtain ⟨m,w,hmp,hw,hd,hcov⟩ := Arc.select hct ht y hpos hbound
    refine ⟨m, fun i => y (w i), fun i => 3*|w i - y (w i)|, hmp,
      fun i => (hy _).1, ?_, ?_, ?_, fun x hx h => hcov x ⟨hx,h⟩⟩
    · intro i
      have hg : 3/4 ≤ a (y (w i)) := (hy _).2
      change 1/2 ≤ a (y (w i))
      linarith
    · intro i
      change 1 / (16 * (N:ℝ)) ≤ 3 * |w i - y (w i)|
      exact (hlen _ (hw i)).trans (by linarith [hpos _ (hw i)])
    · apply le_trans _ (Arc.int_bound hn hm)
      apply Arc.budget w (fun i => y (w i)) (fun i => (hw i).1)
        (fun i => (hy _).1) hd (by fun_prop)
      · intro x
        nlinarith [ha₀ x, ha₁ x]
      · intro i z hz
        have hi : z ∈ Icc (-π) π :=
          Ioc_subset_Icc_self (Arc.seg_subset (hw i).1 (hy _).1 hz)
        have hz' : a z < 3/4 := by
          refine lt_of_not_ge (fun h => ?_)
          have he : |w i - y (w i)| ≤ |w i - z| := hminy (w i) (show z ∈ G from ⟨hi,h⟩)
          exact (not_lt.mpr he) (Arc.inside hz).1
        nlinarith [ha₀ z]
  · obtain ⟨b,hb,hba⟩ := hneG
    have hba' : 3/4 ≤ a b := hba
    refine ⟨1, fun _ => b, fun _ => 1/(16*(N:ℝ)), by norm_num, fun _ => hb,
      fun _ => (show 1/2 ≤ a b by linarith), fun _ => le_rfl, ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      rw [div_le_div_iff₀ (by positivity) hn']
      have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
      nlinarith [mul_le_mul_of_nonneg_right hs' hn'.le]
    · exact fun x hx h => (ht ⟨x,hx,h⟩).elim

#print axioms arc_cover
end Circ
end
