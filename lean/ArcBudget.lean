import ArcPack

/-! Sum the local budgets with nonnegative weights. The finite intervals
do not have to be disjoint. -/
open Real MeasureTheory Set
noncomputable section
namespace Circ

lemma arc_integral_le {m : ℕ} (c L : Fin m → ℝ) {H R : ℝ → ℝ}
    (hH : Continuous H) (hH₀ : ∀ x, 0 ≤ H x) (hR : Continuous R) (hR₀ : ∀ x, 0 ≤ R x)
    (hcov : ∀ x ∈ Icc (-π) π, H x ≤ R x ∨ ∃ i, x ∈ Icc (c i-L i) (c i+L i)) :
    (∫ x, H x ∂μ) ≤ (∫ x, R x ∂μ) + ∑ i, ∫ x in Icc (c i-L i) (c i+L i), H x ∂μ := by
  let g (i : Fin m) := (Icc (c i-L i) (c i+L i)).indicator H
  have gi (i) (_ : i ∈ Finset.univ) : Integrable (g i) μ :=
    (int_cont hH).indicator measurableSet_Icc
  have gp (i) (x : ℝ) : 0 ≤ g i x := Set.indicator_nonneg (fun x _ => hH₀ x) x
  calc
    _ ≤ ∫ x, R x + ∑ i, g i x ∂μ := by
      refine integral_mono_ae (int_cont hH) ((int_cont hR).add
        (integrable_finset_sum Finset.univ (f := g) gi)) ?_
      filter_upwards [Circ.ae] with x hx
      rcases hcov x hx with he | ⟨i,hi⟩
      · exact he.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => gp i x)))
      · refine le_add_of_nonneg_of_le (hR₀ x) ?_
        have hh : g i x = H x := Set.indicator_of_mem hi _
        exact hh.ge.trans (Finset.single_le_sum (f := fun j => g j x)
          (fun j _ => gp j x) (Finset.mem_univ i))
    _ = _ := by
      rw [integral_add (int_cont hR) (integrable_finset_sum Finset.univ (f := g) gi),
        integral_finset_sum _ (f := g) gi]
      simp_rw [g, integral_indicator measurableSet_Icc]

lemma arc_weighted_le {m : ℕ} (c L : Fin m → ℝ) {H R : ℝ → ℝ}
    (hH : Continuous H) (hH₀ : ∀ x, 0 ≤ H x) (hR : Continuous R) (hR₀ : ∀ x, 0 ≤ R x)
    (hcov : ∀ x ∈ Icc (-π) π, H x ≤ R x ∨ ∃ i, x ∈ Icc (c i-L i) (c i+L i))
    {W : ℝ → ℝ} (hW : Continuous W) (hW₀ : ∀ x, 0 ≤ W x) :
    (∫ x, W x * H x ∂μ) ≤ (∫ x, W x * R x ∂μ) +
        ∑ i, ∫ x in Icc (c i-L i) (c i+L i), W x * H x ∂μ := by
  apply arc_integral_le c L (hW.mul hH) (fun x => mul_nonneg (hW₀ x) (hH₀ x))
    (hW.mul hR) (fun x => mul_nonneg (hW₀ x) (hR₀ x))
  exact fun x hx => (hcov x hx).imp_left (fun h => mul_le_mul_of_nonneg_left h (hW₀ x))

lemma arc_total_le {m N s : ℕ} (c L U : Fin m → ℝ) {H R : ℝ → ℝ}
    (hH : Continuous H) (hH₀ : ∀ x, 0 ≤ H x) (hR : Continuous R) (hR₀ : ∀ x, 0 ≤ R x)
    (hcov : ∀ x ∈ Icc (-π) π, H x ≤ R x ∨ ∃ i, x ∈ Icc (c i-L i) (c i+L i))
    (hri : (∫ x, R x ∂μ) ≤ 16*(s:ℝ)/N)
    (hus : (∑ i, U i) ≤ 16777216*(s:ℝ)^2/N)
    (hmass : ∀ i, (∫ x in Icc (c i-L i) (c i+L i), H x ∂μ) ≤ U i) :
    (∫ x, H x ∂μ) ≤ 16*(s:ℝ)/N + 16777216*(s:ℝ)^2/N :=
  (arc_integral_le c L hH hH₀ hR hR₀ hcov).trans (add_le_add hri
    ((Finset.sum_le_sum (fun i _ => hmass i)).trans hus))

#print axioms arc_weighted_le
#print axioms arc_total_le
end Circ
end
