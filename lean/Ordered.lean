import EClaims

/-! Distinct ordered frequencies give the same class of functions after
combining coincident frequencies and adding zero coefficients. -/
namespace Weighted
open Finset

theorem ordered {s : ℕ} (a : Fin s → ℂ) (v : Fin s → ℝ) :
    ∃ (b : Fin s → ℂ) (u : Fin s → ℝ), StrictMono u ∧ RealWave a v = RealWave b u := by
  classical
  have hc : (univ.image v).card ≤ s := card_image_le.trans (by simp)
  obtain ⟨t,hv,ht⟩ := Infinite.exists_superset_card_eq (univ.image v) s hc
  let e := t.orderIsoOfFin ht
  let u : Fin s → ℝ := fun j => (e j).val
  let g : Fin s → Fin s := fun i => e.symm ⟨v i, hv (mem_image_of_mem _ (mem_univ i))⟩
  have hg (i : Fin s) : u (g i) = v i := by simp [u,g]
  let b : Fin s → ℂ := fun j => ∑ i ∈ univ.filter (fun i => g i = j), a i
  refine ⟨b,u,fun _ _ h => e.strictMono h,?_⟩
  funext x
  unfold RealWave
  rw [← Finset.sum_fiberwise univ g]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold b
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hvi : v i = u j := (hg i).symm.trans (congrArg u (mem_filter.mp hi).2)
  rw [hvi]

#print axioms ordered
end Weighted
