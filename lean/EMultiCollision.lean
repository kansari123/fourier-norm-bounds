import EMultiBase

/-!
The exact Fourier lower bound from finite differences. The functions used
in the limit are genuine discrete sums, with purely imaginary exponents.
-/
namespace EMulti

noncomputable section
open Filter Topology

private def exprel := Function.update (slope Complex.exp 0) 0 (1 : ℂ)

private theorem exprel_cont : Continuous exprel := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [exprel, continuousAt_update_same]
    simpa only [Complex.exp_zero] using
      (hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_exp 0))
  · rw [exprel, continuousAt_update_of_ne hz]
    change ContinuousAt (fun y : ℂ => slope Complex.exp 0 y) z
    simp only [slope_def_field, sub_zero, Complex.exp_zero]
    exact (Complex.continuous_exp.continuousAt.sub continuousAt_const).div
      continuousAt_id hz

private def phase (ε : ℝ) := Complex.I * (ε : ℂ)

private def approxId (ε t : ℝ) := (t : ℂ) * exprel (phase ε * (t : ℂ))

private theorem approxId_cont : Continuous (Function.uncurry approxId) := by
  change Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) * exprel (phase p.1 * (p.2 : ℂ)))
  unfold phase
  exact Continuous.mul (by fun_prop) (exprel_cont.comp (by fun_prop))

private theorem approxId_zero (t : ℝ) : approxId 0 t = t := by
  rw [approxId, phase, Complex.ofReal_zero, mul_zero, zero_mul, exprel, Function.update_self, mul_one]

private theorem approxId_eq (ε t : ℝ) (hε : ε ≠ 0) :
    approxId ε t = (Complex.exp (phase ε * t) - 1) / phase ε := by
  have hp : phase ε ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε)
  by_cases ht : t = 0
  · simp [ht, approxId]
  have ht' := Complex.ofReal_ne_zero.mpr ht
  rw [approxId, exprel, Function.update_of_ne (mul_ne_zero hp ht'), slope_def_field,
    Complex.exp_zero, sub_zero]
  field_simp
  ring

private def bCoeff (ε : ℝ) (j k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + j) * (j.choose k : ℂ) / phase ε ^ j

private theorem approxId_pow (ε t : ℝ) (hε : ε ≠ 0) {q : ℕ} (j : Fin q) :
    approxId ε t ^ (j : ℕ) =
    ∑ k : Fin q, bCoeff ε (j : ℕ) k * Complex.exp (((k : ℕ) : ℂ) * phase ε * t) := by
  let g := fun k : ℕ => bCoeff ε j k * Complex.exp ((k : ℂ) * phase ε * t)
  rw [approxId_eq ε t hε, div_pow, sub_pow, Finset.sum_div]
  change _ = ∑ k : Fin q, g k.val
  rw [Fin.sum_univ_eq_sum_range]
  have hsub : Finset.range ((j : ℕ) + 1) ⊆ Finset.range q :=
    Finset.range_mono j.isLt
  rw [← Finset.sum_subset (f:=g) hsub (by
    intro k _ hk
    have hkj : (j : ℕ) < k := by
      simpa [Finset.mem_range] using hk
    simp [g, bCoeff, Nat.choose_eq_zero_of_lt hkj])]
  refine Finset.sum_congr rfl ?_
  intro k _
  unfold g bCoeff
  rw [mul_assoc (k:ℂ), Complex.exp_nat_mul, one_pow]
  ring

private def collision {q : ℕ} (b : Fin q → ℝ) (ε t : ℝ) : ℂ :=
  ∑ j : Fin q, (b j : ℂ) * approxId ε t ^ (j : ℕ)

private theorem collision_cont {q : ℕ} (b : Fin q → ℝ) :
    Continuous (Function.uncurry (collision b)) := by
  change Continuous (fun p : ℝ × ℝ => ∑ i : Fin q, (b i : ℂ) * approxId p.1 p.2 ^ (i:ℕ))
  refine continuous_finset_sum _ (fun i _ => ?_)
  exact continuous_const.mul (approxId_cont.pow _)

private theorem collision_expand {q : ℕ} (b : Fin q → ℝ) (ε : ℝ) (hε : ε ≠ 0) :
    ∃ a w : Fin q → ℂ, (∀ i, (w i).re = 0) ∧
    ∀ t : ℝ, collision b ε t = ∑ i, a i * Complex.exp (w i * (t : ℂ)) := by
  refine ⟨fun k => ∑ j : Fin q, (b j:ℂ) * bCoeff ε j k,
    fun k => ((k:ℕ):ℂ) * phase ε, ?_, ?_⟩
  · intro k
    simp [phase]
  · intro t
    simp only [collision, approxId_pow ε t hε, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

theorem wave_append {n m : ℕ} {f g : ℝ → ℂ} (hf : Wave n f) (hg : Wave m g) :
    Wave (n+m) (fun t => f t + g t) := by
  obtain ⟨a,w,hw,hf⟩ := hf
  obtain ⟨b,v,hv,hg⟩ := hg
  refine ⟨Fin.append a b, Fin.append w v, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hw j
    | right j => simpa only [Fin.append_right] using hv j
  · intro t
    dsimp only
    rw [Fin.sum_univ_add, hf, hg]
    simp only [Fin.append_left, Fin.append_right]

theorem wave_mod {m : ℕ} {g : ℝ → ℂ} (hg : Wave m g) (u : ℝ) :
    Wave m (fun t => Rot u t * g t) := by
  obtain ⟨a,w,hw,hg⟩ := hg
  let v := ((2 * Real.pi * (-u) : ℝ) : ℂ) * Complex.I
  refine ⟨a, fun j => v + w j, fun j => by simp [v, hw], ?_⟩
  intro t
  have he : Rot u t = Complex.exp (v * t) := by
    unfold Rot v
    push_cast
    congr 1
    ring
  dsimp only
  rw [he,hg,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [add_mul,Complex.exp_add]
  ring
theorem collision_step {C : ℝ} {n m : ℕ} {W : ℝ → ℝ} {p : ℝ}
    (hc : Claim C (n+m) W p) (hw : Continuous W) (P : Polynomial ℝ) (hp : P.natDegree < m)
    (f : ℝ → ℂ) (hf : Wave n f) (u : ℝ) :
    ‖f 0 + ↑(p + P.eval 0)‖^4 ≤ C * ∫ t in (0:ℝ)..1,
      Pot (‖f t + Rot u t * ↑(P.eval t)‖^2) (W t) := by
  have hfc : Continuous f := by
    obtain ⟨a,w,_,h⟩ := hf
    rw [funext h]
    fun_prop
  let b : Fin m → ℝ := fun j => P.coeff j
  let G := fun ε t => f t + Rot u t * collision b ε t
  have hg : Continuous (Function.uncurry G) := by
    change Continuous (fun x : ℝ × ℝ => f x.2 + Rot u x.2 * collision b x.1 x.2)
    exact (hfc.comp continuous_snd).add ((show Continuous (fun x : ℝ × ℝ => Rot u x.2) by
        unfold Rot; fun_prop).mul (collision_cont b))
  have h₁ : Continuous (fun ε => ‖G ε 0 + ↑p‖^4) :=
    ((hg.comp (continuous_id.prodMk continuous_const)).add continuous_const).norm.pow _
  have h₂ : Continuous (fun ε => C * ∫ t in (0:ℝ)..1, Pot (‖G ε t‖^2) (W t)) := by
    apply continuous_const.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun x : ℝ × ℝ => Pot (‖Function.uncurry G x‖^2) (W x.2))
    unfold Pot
    fun_prop
  have hlim : ‖G 0 0 + ↑p‖^4 ≤ C * ∫ t in (0:ℝ)..1, Pot (‖G 0 t‖^2) (W t) := by
    apply le_of_tendsto_of_tendsto (b:=𝓝[≠] (0:ℝ))
      (tendsto_nhdsWithin_of_tendsto_nhds (h₁.tendsto 0))
      (tendsto_nhdsWithin_of_tendsto_nhds (h₂.tendsto 0))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hc _ (wave_append hf (wave_mod (collision_expand b ε hε) u))
  have he (t : ℝ) : collision b 0 t = ↑(P.eval t) := by
    rw [Polynomial.eval_eq_sum_range' hp t, ← Fin.sum_univ_eq_sum_range]
    simp only [collision, b, approxId_zero, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  have h0 : G 0 0 + ↑p = f 0 + ↑(p + P.eval 0) := by
    simp only [G, he, Rot, zero_mul, neg_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      one_mul, Complex.ofReal_add]
    ring
  rw [h0] at hlim
  simpa only [G, he] using hlim

#print axioms collision_step
end
end EMulti

namespace EMulti
open Filter Topology
theorem polyPath {s : ℕ} (P : Polynomial ℝ) (hp : P.natDegree < s) :
    ∃ G : ℝ → ℝ → ℂ, Continuous (Function.uncurry G) ∧
    (∀ t, G 0 t = ↑(P.eval t)) ∧ (∀ ε, ε ≠ 0 → Wave s (G ε)) := by
  let b : Fin s → ℝ := fun j => P.coeff j
  refine ⟨collision b, collision_cont b, ?_, collision_expand b⟩
  intro t
  rw [Polynomial.eval_eq_sum_range' hp t, ← Fin.sum_univ_eq_sum_range]
  simp only [collision, b, approxId_zero, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
end EMulti
