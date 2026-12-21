import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology

open Set MeasureTheory Filter
namespace Circ

/-- Finite-dimensional compactness of a convex hull, from Carathéodory's theorem. -/
private theorem compact_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Set E) (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let C (n : ℕ) := (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    ((stdSimplex ℝ (Fin n)) ×ˢ {z : Fin n → E | ∀ i, z i ∈ s})
  have hc (n : ℕ) : IsCompact (C n) := by
    have hpi : IsCompact { z : Fin n → E | ∀ i, z i ∈ s} :=
      isCompact_pi_infinite (s := fun _ : Fin n => s) (fun _ => hs)
    exact ((isCompact_stdSimplex _).prod hpi).image (by fun_prop)
  have he : convexHull ℝ s = ⋃ n ∈ Set.Iic (Module.finrank ℝ E + 1), C n := by
    ext y
    simp only [mem_iUnion, exists_prop, mem_Iic]
    constructor
    · intro hy
      obtain ⟨ι, fi, z, w, hz, hlin, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hy
      have hk : Fintype.card ι ≤ Module.finrank ℝ E + 1 := by
        rcases isEmpty_or_nonempty ι with h|h₀
        · simp
        obtain ⟨i₀⟩ := h₀
        have hdim := ((affineIndependent_iff_linearIndependent_vsub ℝ z i₀).mp hlin).fintype_card_le_finrank
        have card_eq : Fintype.card {i // i ≠ i₀} = Fintype.card ι - 1 := by
          simp
        omega
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, hk, ⟨(w ∘ e, z ∘ e), ?_, ?_⟩⟩
      · exact ⟨⟨fun i => (hw (e i)).le, (e.sum_comp w).trans hw1⟩,fun i => hz (mem_range_self (e i))⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans hsum
    · rintro ⟨n, _, ⟨⟨w,z⟩, hwz, rfl⟩⟩
      exact mem_convexHull_of_exists_fintype w z hwz.1.1 hwz.1.2 hwz.2 rfl
  rw [he]
  exact (Set.finite_Iic _).isCompact_biUnion (fun n _ => hc n)


theorem quad_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : Set ℝ} (hs : IsCompact s) (hν : ∀ᵐ y ∂ν, y ∈ s)
    {F : ℝ → E} (hF : Continuous F) (hi : Integrable F ν) :
    ∃ (r : ℕ) (x w : Fin r → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ L : E →L[ℝ] ℝ, (∫ y, L (F y) ∂ν) = ∑ i, w i * L (F (x i)) := by
  let t := F '' s
  have hc : IsClosed (convexHull ℝ t) := (compact_hull _ (hs.image hF)).isClosed
  have hmem : (∫ x, F x ∂ν) ∈ convexHull ℝ t := by
    refine (convex_convexHull ℝ t).integral_mem hc ?_ hi
    filter_upwards [hν] with x hx
    exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  obtain ⟨ι, fi, w, z, hw, h1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  change ∀ k, ∃ x ∈ s, F x = z k at hz
  choose x hx hz' using hz
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, x ∘ e, w ∘ e, fun k => hw (e k), (e.sum_comp w).trans h1, ?_⟩
  intro L
  rw [L.integral_comp_comm hi, ← he, map_sum]
  simp_rw [map_smul, smul_eq_mul, ← hz']
  exact (e.sum_comp (fun i => w i * L (F (x i)))).symm
end Circ
