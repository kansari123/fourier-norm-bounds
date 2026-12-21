import CircDef
import EDampFractional

/-! Periodic logarithmic damping and its three-copy realization on a
compact interval. The estimate for translation energy needs no
separation hypotheses on the centers. -/
open Real MeasureTheory Set Finset
noncomputable section
namespace Circ
variable {m : ℕ} [NeZero m] {U c : Fin m → ℝ} {eps : ℝ}

def arc (x : ℝ) := arccos (cos x)
lemma arc_nn (x : ℝ) : 0 ≤ arc x := arccos_nonneg _
lemma arc_per : Function.Periodic arc (2*π) := fun x => by simp [arc]
lemma arc_eq {x : ℝ} (hx : |x| ≤ π) : arc x = |x| := by
  unfold arc
  simpa using arccos_cos (abs_nonneg x) hx
lemma arc_le (x : ℝ) : arc x ≤ |x| := by
  rcases le_total |x| π with h|h
  · exact (arc_eq h).le
  · exact (arccos_le_pi _).trans h

def G (U c : Fin m → ℝ) (eps x : ℝ) :=
  univ.sup' univ_nonempty (fun i => Damp.trough (U i) eps (arc (x - c i)))

lemma G_periodic (U c : Fin m → ℝ) (eps : ℝ) : Function.Periodic (G U c eps) (2*π) := by
  intro x
  simp only [G, show ∀ i, x+2*π-c i = x-c i + 2*π by intro; ring, arc,cos_add_two_pi]

lemma G_cont (hU : ∀ i, 0 < U i) (he : 0 < eps) :
    Continuous (G U c eps) := by
  apply Continuous.finset_sup'_apply (f := fun i x => Damp.trough (U i) eps (arc (x-c i)))
    univ_nonempty
  intro i _
  have hi := hU i
  unfold Damp.trough
  apply continuous_const.max
  apply Continuous.log
  · exact continuous_const.div (by unfold arc; fun_prop)
      (fun x => (add_pos_of_nonneg_of_pos (arc_nn _) he).ne')
  · intro x
    have := arc_nn (x-c i)
    positivity

lemma G_nn (U c : Fin m → ℝ) (eps x : ℝ) : 0 ≤ G U c eps x :=
  (Damp.trough_nonneg (U 0) eps (arc (x - c 0))).trans (le_sup' (fun j => Damp.trough (U j) eps (arc (x-c j))) (mem_univ (0 : Fin m)))

lemma G_exp (hU : ∀ i, 0 < U i) (he : 0 < eps) (x : ℝ) (i : Fin m) :
    exp (-G U c eps x) ≤ (|x-c i|+eps)/U i := by
  have hu := hU i
  have ha := arc_nn (x-c i)
  have hb : Real.log (U i / (arc (x-c i)+eps)) ≤ G U c eps x :=
    (le_max_right 0 _).trans (le_sup' (fun j => Damp.trough (U j) eps (arc (x-c j))) (mem_univ i))
  rw [exp_neg]
  have hc : U i / (arc (x-c i)+eps) ≤ exp (G U c eps x) := (log_le_iff_le_exp (by positivity)).mp hb
  have hh := one_div_le_one_div_of_le (by positivity) hc
  rw [one_div, one_div, inv_div] at hh
  exact hh.trans (div_le_div_of_nonneg_right (add_le_add_right (arc_le _) _) hu.le)

def tri (m : ℕ) := (Fintype.equivFin (Fin m × Fin 3)).symm
def U3 (U : Fin m → ℝ) (j : Fin (Fintype.card (Fin m × Fin 3))) := U (tri m j).1
def offset : Fin 3 → ℝ := ![0,2*π,-2*π]
def c3 (c : Fin m → ℝ) (j : Fin (Fintype.card (Fin m × Fin 3))) :=
  offset (tri m j).2 - c (tri m j).1

omit [NeZero m] in
lemma U3sum (U : Fin m → ℝ) : ∑ j, √(U3 U j) = 3 * ∑ i, √(U i) := by
  unfold U3
  rw [Equiv.sum_comp (tri m) (fun p => √(U p.1)), Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Fin.sum_univ_three]
  ring

lemma arc_rep {x : ℝ} (hx : x ∈ Icc (-(3*π)) (3*π)) :
    ∃ j : Fin 3, arc x = |x+offset j| := by
  obtain ⟨h1,h2⟩ := hx
  by_cases hl : x < -π
  · refine ⟨1,?_⟩
    change arc x = |x+2*π|
    rw [← arc_per x]
    exact arc_eq (abs_le.mpr ⟨by linarith,by linarith⟩)
  by_cases hr : π < x
  · refine ⟨2,?_⟩
    change arc x = |x+(-2*π)|
    rw [show x + (-2:ℝ)*π = x-2*π by ring, ← arc_per.sub_eq x]
    exact arc_eq (abs_le.mpr ⟨by linarith,by linarith⟩)
  refine ⟨0,?_⟩
  change arc x = |x+0|
  rw [add_zero]
  exact arc_eq (abs_le.mpr ⟨by linarith,by linarith⟩)

lemma arc_off (x : ℝ) (i : Fin 3) : arc x ≤ |x+offset i| := by
  fin_cases i
  · simpa [offset] using arc_le x
  · simpa [offset,arc] using arc_le (x+2*π)
  · have := arc_le (x-2*π)
    rw [arc_per.sub_eq] at this
    simpa [offset, sub_eq_add_neg] using this

lemma G_profile (hU : ∀ i, 0 < U i) (he : 0 < eps) (hc : ∀ i, c i ∈ Icc (-π) π)
    {x : ℝ} (hx : x ∈ Icc (-(2*π)) (2*π)) :
    G U c eps x = Damp.profile (U3 U) (c3 c) eps x := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    obtain ⟨j,hj⟩ := arc_rep (x := x-c i)
      ⟨by linarith [hx.1, (hc i).2],by linarith [hx.2, (hc i).1]⟩
    let k := (tri m).symm (i,j)
    refine le_trans ?_ (Finset.le_sup' (fun l =>
      Damp.trough (U3 U l) eps |x+c3 c l|) (mem_univ k))
    simp only [U3,c3,k,Equiv.apply_symm_apply,hj]
    rw [show x-c i+offset j = x+(offset j-c i) by ring]
  · apply Finset.sup'_le
    intro k _
    let i := (tri m k).1
    let j := (tri m k).2
    refine le_trans ?_ (Finset.le_sup' (fun l =>
      Damp.trough (U l) eps (arc (x-c l))) (mem_univ i))
    have hi := hU i
    have ha := arc_nn (x-c i)
    change Damp.trough (U i) eps |x+(offset j-c i)| ≤ _
    rw [show x+(offset j-c i) = x-c i+offset j by ring]
    apply max_le_max le_rfl
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hi.le
      (by positivity) (add_le_add_right (arc_off _ _) _))

end Circ
end
