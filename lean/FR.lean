import FRCompact
import FRPair
import FRFlip

/-!
A finite sum-of-squares version of Fejér–Riesz factorization. Maximize
one coordinate at zero over representations with the given boundary norm.
If a second coordinate is nonzero, strip its initial monomial and rotate
the pair to increase the first coordinate strictly. Thus the maximizer is
scalar. Reflection excludes zeros in the open disk.
-/

namespace FR
open Finset Polynomial

variable {ι : Type*} [Fintype ι]

private theorem replace_one {P Q : ι → ℂ[X]} {n : ℕ} (hv : Valid P n Q)
    (i : ι) (R : ℂ[X]) (hd : R.natDegree ≤ n)
    (he : ∀ z : ℂ, ‖z‖ = 1 → ‖R.eval z‖ = ‖(Q i).eval z‖) :
    ∃ A, Valid P n A ∧ A i = R := by
  classical
  let A (k : ι) := if k = i then R else Q k
  refine ⟨A, ⟨?_, ?_⟩, by simp [A]⟩
  · intro k
    unfold A
    split
    · exact hd
    · exact hv.1 k
  · intro z hz
    rw [← hv.2 z hz]
    apply sum_congr rfl
    intro k _
    by_cases hk : k = i
    · simp [hk, A, he z hz]
    · simp [hk, A]

private theorem vanish {P Q : ι → ℂ[X]} {n : ℕ} (hv : Valid P n Q) (i : ι)
    (hm : ∀ A, Valid P n A → ‖(A i).eval 0‖ ≤ ‖(Q i).eval 0‖) (j : ι) (hj : j ≠ i) :
    Q j = 0 := by
  classical
  by_contra hne
  obtain ⟨A,B,ha,hb,he,hl⟩ := gain_pair (Q i) (Q j) (hv.1 i) (hv.1 j) hne
  let R (k : ι) := if k = i then A else if k = j then B else Q k
  apply (not_le_of_gt hl)
  have hre : R i = A := by simp [R]
  rw [← hre]
  apply hm
  constructor
  · intro k
    unfold R
    split
    · exact ha
    split
    · exact hb
    exact hv.1 k
  · intro z hz
    rw [← hv.2 z hz]
    have hs (U : ι → ℂ[X]) :
        ∑ k, ‖(U k).eval z‖^2 =
          (∑ k ∈ (univ.erase j).erase i, ‖(U k).eval z‖^2) +
            (‖(U i).eval z‖^2 + ‖(U j).eval z‖^2) := by
      rw [← add_assoc, sum_erase_add _ _ (mem_erase.mpr ⟨hj.symm, mem_univ _⟩),
        sum_erase_add _ _ (mem_univ j)]
    rw [hs R, hs Q, hre, show R j = B by simp [R, hj], he z hz]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hki := (mem_erase.mp hk).1
    have hkj := (mem_erase.mp (mem_erase.mp hk).2).1
    simp only [R, if_neg hki, if_neg hkj]

/-- Polynomial outer spectral factor for the boundary sum of squares
of a nonzero finite family of complex polynomials. -/
theorem outer (P : ι → ℂ[X]) (n : ℕ) (hd : ∀ i, (P i).natDegree ≤ n)
    (hne : ∃ i, P i ≠ 0) :
    ∃ Q : ℂ[X], Q.natDegree ≤ n ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖^2 = ∑ i, ‖(P i).eval z‖^2) ∧
      (∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0) := by
  classical
  obtain ⟨i, hi⟩ := hne
  obtain ⟨Q, hv, hm⟩ := exists_max P n hd i
  have h0 : (Q i).eval 0 ≠ 0 := by
    obtain ⟨U, hu, he, hz⟩ := strip_zero (P i) hi
    obtain ⟨A, hA, ha⟩ := replace_one (P := P) (Q := P) ⟨hd, fun _ _ => rfl⟩
      i U (hu.trans (hd i)) hz
    have h := hm A hA
    rw [ha] at h
    exact norm_pos_iff.mp ((norm_pos_iff.mpr he).trans_le h)
  refine ⟨Q i, hv.1 i, ?_, ?_⟩
  · intro z hz
    rw [← hv.2 _ hz, sum_eq_single_of_mem i (mem_univ _)]
    intro j _ hj
    simp [vanish hv i hm j hj]
  · intro z hz he
    obtain ⟨U, hu, he', hl⟩ := flip_root (Q i) h0 z hz he
    obtain ⟨A, hA, ha⟩ := replace_one hv i U (hu.trans (hv.1 i)) he'
    exact (not_le_of_gt hl) (by simpa only [ha] using hm A hA)

end FR
#print axioms FR.outer
