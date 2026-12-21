import ArcCover
import CircKernel
import LocalMass

/-! Angular localization of the logarithmic mass. The intervals are allowed
to overlap, and each has an individual mass budget. Outside their union,
a continuous function with small integral dominates the logarithm. -/
open Real MeasureTheory Set Polynomial
noncomputable section
namespace Circ

namespace Arc

lemma sqrt_budget {N s m : ℕ} (hN : 0 < N) (L : Fin m → ℝ)
    (hp : ∀ i, 0 < L i) (hl : (∑ i, L i) ≤ 128 * (s : ℝ) / N) :
    (∑ i, √(1024 * (N : ℝ) * (L i)^2)) ≤ 4096 * (s : ℝ) / √(N : ℝ) := by
  have he (i : Fin m) : √(1024 * (N : ℝ) * (L i)^2) = 32 * √(N : ℝ) * L i := by
    rw [← show (32 * √(N : ℝ) * L i)^2 = 1024 * (N : ℝ) * (L i)^2 from by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring, Real.sqrt_sq (by have := hp i; positivity)]
  simp_rw [he]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 32 * √(N : ℝ))).trans_eq ?_
  have hn : (0 : ℝ) < N := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt hn.le]
  ring

lemma sq_budget {N s m : ℕ} (U : Fin m → ℝ)
    (hp : ∀ i, 0 < U i) (hl : (∑ i, √(U i)) ≤ 4096 * (s : ℝ) / √(N : ℝ)) :
    (∑ i, U i) ≤ 16777216 * (s:ℝ)^2 / N := by
  calc
    _ = ∑ i, (√(U i))^2 := by simp_rw [Real.sq_sqrt (hp _).le]
    _ ≤ (∑ i, √(U i))^2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)
    _ ≤ (4096 * (s : ℝ) / √(N : ℝ))^2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) hl 2
    _ = _ := by rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; norm_num

lemma small_log {t : ℝ} (h : 1/2 ≤ t) (ht : t ≤ 1) :
    -2 * Real.log t ≤ 4 * (1-t^2) := by
  have hp : 0 < t := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have huv : t⁻¹ ≤ 3 - 2*t := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith
  nlinarith

end Arc

theorem arc_pack {N s : ℕ} (hs : 1 ≤ s) (hN : 100*s ≤ N) (B : ℂ[X])
    (hd : B.natDegree < N) (hz : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0)
    (hu : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖B.eval z‖ ≤ 1)
    (hm : (∫ x, 1 - ‖B.eval (e x)‖^2 ∂μ) ≤ 2*(s:ℝ)/N) :
    ∃ (m : ℕ) (c L U : Fin m → ℝ) (R : ℝ → ℝ),
      0 < m ∧ (∀ i, c i ∈ Icc (-π) π) ∧ (∀ i, 1/(16*(N:ℝ)) ≤ L i) ∧
      (∑ i, L i) ≤ 128*(s:ℝ)/N ∧ (∀ i, 0 < U i) ∧
      (∑ i, √(U i)) ≤ 4096*(s:ℝ)/√(N:ℝ) ∧
      (∑ i, U i) ≤ 16777216*(s:ℝ)^2/N ∧
      (∀ i, (∫ y in Icc (c i-L i) (c i+L i), -2*Real.log ‖B.eval (e y)‖ ∂μ) ≤ U i) ∧
      Continuous R ∧ (∀ x, 0 ≤ R x) ∧ (∫ x, R x ∂μ) ≤ 16*(s:ℝ)/N ∧
      ∀ x ∈ Icc (-π) π, -2*Real.log ‖B.eval (e x)‖ ≤ R x ∨
          ∃ i, x ∈ Icc (c i-L i) (c i+L i) := by
  have hnu : ∀ z : ℂ, ‖z‖ = 1 → ‖B.eval z‖ ≤ 1 := fun z h => hu z h.le
  let a : ℝ → ℝ := fun x => ‖B.eval (e x)‖
  have ha : Continuous a := (B.continuous.comp e_cont).norm
  have ha₁ : ∀ x, a x ≤ 1 := fun x => hu (e x) (norm_e x).le
  have hlip (x y : ℝ) : |a x - a y| ≤ 3*(N:ℝ)*|x-y| := by
    refine (abs_norm_sub_norm_le (B.eval (e x)) (B.eval (e y))).trans ?_
    apply (bernstein B hnu hd (norm_e x).le (norm_e y).le).trans
    exact mul_le_mul_of_nonneg_left (e_lip x y) (by positivity)
  obtain ⟨m,c,L,hmp,hc,hmc,hL,hLs,hcov⟩ := arc_cover hs hN ha
    (fun _ => norm_nonneg _) ha₁ hlip hm
  let U (i) := 1024 * (N:ℝ) * (L i)^2
  let R (x) := 4 * (1 - (a x)^2)
  have hNp := Nat.zero_lt_of_lt hd
  have hLp (i) : 0 < L i := lt_of_lt_of_le (by positivity) (hL i)
  have hUp (i) : 0 < U i := by unfold U; have := hLp i; positivity
  have hsqrt : (∑ i, √(U i)) ≤ 4096*(s:ℝ)/√(N:ℝ) := Arc.sqrt_budget hNp L hLp hLs
  refine ⟨m,c,L,U,R,hmp,hc,hL,hLs,hUp,hsqrt,Arc.sq_budget U hUp hsqrt,?_,?_,?_,?_,?_⟩
  · intro i
    apply log_mass B hnu hd hz (hmc i) (hL i)
    intro y hy
    apply (chord_upper _).trans
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2]
  · exact continuous_const.mul (continuous_const.sub (ha.pow 2))
  · intro x
    apply mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    have ha₀ : 0 ≤ a x := norm_nonneg _
    nlinarith [ha₁ x]
  · unfold R
    rw [integral_const_mul]
    have hsmall : (∫ x, 1 - (a x)^2 ∂μ) ≤ 2*(s:ℝ)/N := hm
    apply (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ) ≤ 4)).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) s]) (by positivity)
  · intro x hx
    rcases le_total (1/2) (a x) with h|h
    · exact Or.inl (Arc.small_log h (ha₁ x))
    · obtain ⟨i,hi⟩ := hcov x hx h
      rw [abs_le] at hi
      exact Or.inr ⟨i,by constructor <;> linarith [hi.1,hi.2]⟩

#print axioms arc_pack
end Circ
end
