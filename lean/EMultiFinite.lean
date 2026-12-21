import EMultiSub

/-! Algebraic completion of the finite target lower bound at input exponent 4.
Raising a ratio inequality to power 4r clears the fourth and r-th roots. -/
noncomputable section
namespace EMulti

def finConst (r : ℝ) : ℝ := (1152:ℝ)^(r-4) * ((40016:ℝ) * 4^4)^r * 32^4

theorem finConst_pos (r : ℝ) : 0 < finConst r := by unfold finConst; positivity

theorem scalar_finite {r N j : ℝ} (hN : 0 < N) (hj : 0 < j) :
    (1152*N)^(r-4) * (40016*j^4/N)^r =
    finConst r * ((j/4)^r/(32*N))^4 := by
  have h4 : (N:ℝ)^(4:ℝ) = N^(4:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast N 4
  have hA : 40016*j^4 = (40016 * 4^4) * (j/4)^4 := by ring
  have hB : ((j/4)^4)^r = ((j/4)^r)^4 := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  unfold finConst
  rw [hA, Real.mul_rpow (by norm_num) hN.le, Real.div_rpow (by positivity) hN.le,
    Real.mul_rpow (by positivity) (by positivity), hB, Real.rpow_sub hN, h4]
  field_simp
  ring

theorem log_bound {s J : ℕ} (hs : 4 ≤ s) (hj : 0 < J) (hlarge : s ≤ 8 * J * 2^J) :
    (s:ℝ)^2 * Real.log (2*s) ≤ 1152 * ((J:ℝ)^3 * ((2:ℝ)^J)^2) := by
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hupper : (s:ℝ) ≤ 8 * (J:ℝ) * 2^J := by exact_mod_cast hlarge
  have hll : Real.log (2*(s:ℝ)) ≤ 18*J := by
    apply (Real.log_le_log (by positivity)
      (show 2*(s:ℝ) ≤ 16*(J:ℝ)*2^J by linarith)).trans
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hx := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num),
      Real.log_le_sub_one_of_pos (show (0:ℝ) < J by positivity),
      mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ J), hj']
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hupper 2) hll
    (Real.log_nonneg (by linarith)) (sq_nonneg _)).trans
  apply le_of_eq
  ring

theorem fin_lower {r : ℝ} (hr : 4 < r) {s : ℕ} (hs : 4 ≤ s)
    (h : ∀ J N : ℕ, J*(2*2^J) ≤ s → 4^J ≤ N → 0<J →
        ∃ f, Wave s f ∧ mass 4 f ≤ 40000*(J:ℝ)/((2:ℝ)^J)^2 + 16*(J:ℝ)^4/N ∧
        ((J:ℝ)/4)^r/(32*N) ≤ mass r f) :
    ∃ f, Wave s f ∧ 0 < mass r f ∧
      ((s:ℝ)^2 * Real.log (2*s))^(r-4) * mass 4 f ^ r ≤ finConst r * (mass r f)^4 := by
  obtain ⟨J,hj,hsmall,hlarge⟩ := bracket hs
  let N : ℕ := J^3 * 4^J
  have hN : 0 < N := by unfold N; positivity
  have hN' : 4^J ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
  have hNval : (N:ℝ) = (J:ℝ)^3 * ((2:ℝ)^J)^2 := by
    unfold N
    push_cast
    rw [←pow_mul, Nat.mul_comm J, pow_mul]
    norm_num
  obtain ⟨f,hf,hf4,hfr⟩ := h J N hsmall hN' hj
  refine ⟨f,hf,lt_of_lt_of_le (by positivity) hfr,?_⟩
  have hval : mass 4 f ≤ 40016*(J:ℝ)^4 / N := by
    refine hf4.trans_eq ?_
    rw [hNval]
    field_simp
    ring
  have hpos : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hlog : 0 ≤ Real.log (2*s) := Real.log_nonneg (by linarith)
  have hlog' : (s:ℝ)^2 * Real.log (2*s) ≤ 1152 * (N:ℝ) :=
    hNval.symm ▸ log_bound hs hj hlarge
  have h1 := Real.rpow_le_rpow (by positivity) hlog' (sub_nonneg.mpr hr.le)
  have h2 := Real.rpow_le_rpow (massPos _) hval (show 0 ≤ r by linarith)
  apply (mul_le_mul h1 h2 (Real.rpow_nonneg (massPos _) _) (by positivity)).trans
  rw [scalar_finite (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfr _) (finConst_pos r).le

#print axioms fin_lower
end EMulti
