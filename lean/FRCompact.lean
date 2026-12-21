import UpperDFT

/-! Compactness of bounded-degree spectral representations.
The fixed boundary sum of squares controls every coefficient by finite
Fourier inversion on the grid with one more point than the degree. -/

namespace FR
open Polynomial Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

def Valid (P : ι → ℂ[X]) (n : ℕ) (A : ι → ℂ[X]) : Prop :=
  (∀ i, (A i).natDegree ≤ n) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ∑ i, ‖(A i).eval z‖^2 = ∑ i, ‖(P i).eval z‖^2)

private def pack {n : ℕ} (x : ι → Fin (n+1) → ℂ) (i : ι) : ℂ[X] :=
  ∑ j : Fin (n+1), monomial j.val (x i j)

private def unpack (n : ℕ) (A : ι → ℂ[X]) (i : ι) (j : Fin (n+1)) : ℂ :=
  (A i).coeff j.val

omit [Fintype ι] in
private theorem pack_degree {n : ℕ} (x : ι → Fin (n+1) → ℂ) (i : ι) :
    (pack x i).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

omit [Fintype ι] in
private theorem pack_unpack {n : ℕ} (A : ι → ℂ[X]) (hA : ∀ i, (A i).natDegree ≤ n) :
    pack (unpack n A) = A := by
  funext i
  unfold pack unpack
  rw [Fin.sum_univ_eq_sum_range (fun k => monomial k ((A i).coeff k))]
  exact ((A i).as_sum_range' _ (Nat.lt_succ_of_le (hA i))).symm

omit [Fintype ι] in
private theorem eval_pack (n : ℕ) (i : ι) (z : ℂ) :
    Continuous (fun x : ι → Fin (n+1) → ℂ => (pack x i).eval z) := by
  simp only [pack, eval_finset_sum, eval_monomial]
  exact continuous_finset_sum _ (fun j _ =>
    ((continuous_apply j).comp (continuous_apply i)).mul continuous_const)

private theorem closed (P : ι → ℂ[X]) (n : ℕ) :
    IsClosed {x : ι → Fin (n+1) → ℂ | Valid P n (pack x)} := by
  have he : {x : ι → Fin (n+1) → ℂ | Valid P n (pack x)} =
      ⋂ z : ℂ, ⋂ _ : ‖z‖ = 1, {x : ι → Fin (n+1) → ℂ |
        ∑ i, ‖(pack x i).eval z‖^2 = ∑ i, ‖(P i).eval z‖^2} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Valid]
    exact and_iff_right (pack_degree x)
  rw [he]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro _
  exact isClosed_eq (continuous_finset_sum _ (fun i _ =>
    ((eval_pack n i z).norm.pow 2))) continuous_const

private theorem bounded_grid (P : ι → ℂ[X]) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ A, Valid P n A → ‖unpack n A‖ ≤ L := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / ((n+1:ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω (n+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  let a (k : ℕ) := Real.sqrt (∑ i, ‖(P i).eval (ω^k)‖^2)
  let L := ∑ k ∈ range (n+1), a k
  have hl : 0 ≤ L := sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  refine ⟨L, hl, ?_⟩
  intro A hA
  apply (pi_norm_le_iff_of_nonneg hl).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hl).mpr
  intro j
  have hb := Ostro.coeff_le_cost (n+1) ω hω (A i) (Nat.lt_succ_of_le (hA.1 i)) j.val j.isLt
  apply le_trans _ (le_trans hb _)
  · exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
  · apply sum_le_sum
    intro k _
    have hk : ‖ω^k‖ = 1 := by rw [norm_pow, Ostro.unit_root_norm (by omega) hω, one_pow]
    unfold a
    rw [← hA.2 _ hk]
    exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun i => ‖(A i).eval (ω^k)‖^2)
      (fun i _ => sq_nonneg _) (mem_univ i))

theorem exists_max (P : ι → ℂ[X]) (n : ℕ) (hd : ∀ i, (P i).natDegree ≤ n) (i : ι) :
    ∃ Q, Valid P n Q ∧ ∀ A, Valid P n A → ‖(A i).eval 0‖ ≤ ‖(Q i).eval 0‖ := by
  obtain ⟨L, _, hl⟩ := bounded_grid P n
  let S := {x : ι → Fin (n+1) → ℂ | Valid P n (pack x)}
  have hS : IsCompact (S ∩ Metric.closedBall 0 L) :=
    (isCompact_closedBall _ _).inter_left (closed P n)
  have hm (A) (hA : Valid P n A) : unpack n A ∈ S ∩ Metric.closedBall 0 L := by
    constructor
    · change Valid P n (pack (unpack n A))
      rwa [pack_unpack A hA.1]
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hl A hA
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn
    ⟨_, hm P ⟨hd, fun _ _ => rfl⟩⟩ ((eval_pack n i 0).norm.continuousOn)
  refine ⟨pack x, hx.1, fun A hA => ?_⟩
  simpa only [Set.mem_setOf_eq, pack_unpack A hA.1] using hmax (hm A hA)

end
end FR
