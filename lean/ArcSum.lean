import ArcSingle
import ArcBudget
import CircKernel
/-!
Overlap is harmless in this estimate. The clipped convolution is
subadditive on nonnegative functions, and the continuous remainder
costs at most its integral because the kernel has mass one.
-/
open Real MeasureTheory Set Finset
noncomputable section
namespace Circ

private lemma clip_sum {m : ℕ} {r a t : ℝ} {v : Fin m → ℝ} (hr : 0 ≤ r)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : ∀ i, 0 ≤ v i) (ht : t ≤ r + ∑ i, v i) :
    a * min 1 t ≤ r + ∑ i, a * min 1 (v i) := by
  by_cases h : ∀ i, v i ≤ 1
  · simp_rw [fun i => min_eq_right (h i), ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ht) ha).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hr ha') le_rfl
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have h₁ : a * min 1 (v i) ≤ ∑ j, a * min 1 (v j) :=
      Finset.single_le_sum (f := fun j => a * min 1 (v j))
        (fun j _ => mul_nonneg ha (le_min zero_le_one (hv j))) (Finset.mem_univ i)
    rw [min_eq_left hi.le] at h₁
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ha).trans
      (h₁.trans (le_add_of_nonneg_left hr))

theorem arc_sum {H K G R : ℝ → ℝ} (hH : Continuous H) (hK : Continuous K)
    (hG : Continuous G) (hR : Continuous R) (hH0 : ∀ x, 0 ≤ H x) (hK0 : ∀ x, 0 ≤ K x)
    (hG0 : ∀ x, 0 ≤ G x) (hR0 : ∀ x, 0 ≤ R x)
    (hKp : Function.Periodic K (2*π)) (hGp : Function.Periodic G (2*π))
    (hu : ∀ x, (∫ y, K (x-y) ∂μ) = 1)
    {m : ℕ} {c L U : Fin m → ℝ} {h : ℝ} (hL : ∀ i, 0 < L i)
    (hU : ∀ i, 0 < U i) (hh : 0 < h)
    (hm : ∀ i, (∫ y in Icc (c i-L i) (c i+L i), H y ∂μ) ≤ U i)
    (hc : ∀ x ∈ Icc (-π) π, H x ≤ R x ∨ ∃ i, x ∈ Icc (c i-L i) (c i+L i))
    (hker : ∀ w v : ℝ, |w| ≤ π → |v| ≤ |w|/4 → K (w+v) ≤ 512*h/(h^2+w^2))
    (hdec : ∀ i x, Real.exp (-G x) ≤ (|x-c i|+16*L i)/U i) :
    (∫ x, Real.exp (-G x)*min 1 (T K H x) ∂μ) ≤
      (∫ x, R x ∂μ) + 1000000*(∑ i, L i) + 1000000*h*√h*(∑ i, Damp.angular (U i) h) := by

  let V := fun (i : Fin m) x => ∫ y in Icc (c i-L i) (c i+L i), K (x-y)*H y ∂μ
  let F := fun i x => Real.exp (-G x) * min 1 (V i x)
  have hv (i : Fin m) (x : ℝ) : 0 ≤ V i x :=
    integral_nonneg (fun y => mul_nonneg (hK0 _) (hH0 _))
  have iF (i : Fin m) (_hi : i ∈ Finset.univ) : Integrable (F i) μ := by
    exact int_cont ((Real.continuous_exp.comp hG.neg).mul
      (continuous_const.min (cont_arc_conv hH hK _ isCompact_Icc)))
  have iR : Integrable (T K R) μ := int_cont (T_cont hK hR)
  calc
    _ ≤ ∫ x, T K R x + ∑ i, F i x ∂μ := by
      refine integral_mono (int_cont (by fun_prop))
        (iR.add (integrable_finset_sum _ iF)) ?_
      intro x
      refine clip_sum (v := fun i => V i x) (T_nonneg hK0 hR0 x) (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hG0 x))) (fun i => hv i x) ?_
      exact arc_weighted_le c L hH hH0 hR hR0 hc (W := fun y => K (x-y))
        (by fun_prop) (fun _ => hK0 _)
    _ ≤ (∫ x, R x ∂μ) + ∑ i, (1000000*L i + 1000000*h*√h*Damp.angular (U i) h) := by
      rw [integral_add iR (integrable_finset_sum _ iF), integral_finset_sum _ iF,
        T_mean hK hKp hu hR]
      refine add_le_add le_rfl (Finset.sum_le_sum ?_)
      intro i _
      exact arc_single hH hK hG hH0 hK0 hG0 hKp hGp (hL i) (hU i) hh (hm i) hker (hdec i)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum, ← Finset.mul_sum, add_assoc]

end Circ
end
#print axioms Circ.arc_sum

