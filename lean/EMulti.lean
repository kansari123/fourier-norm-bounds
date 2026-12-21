import EMultiEnergy
import EMultiCollision
noncomputable section
namespace EMulti
open Polynomial

/-- Spend k clusters of m frequencies with the same envelope. -/
theorem copies {c : ℝ} (hc : 0 ≤ c) {n m : ℕ} {W : ℝ → ℝ}
    (hw : Continuous W) (p : ℝ) (P : ℝ[X]) (hp : P.natDegree < m) (k : ℕ)
    (h : Claim c (n + k*m) W p) :
    Claim c n (fun t => W t + k * (P.eval t)^2) (p + k * P.eval 0) := by
  induction k generalizing n with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm] at h
    have hs := ih (n:=n+m) h
    have hcont : Continuous (fun t => W t + k * (P.eval t)^2) :=
      hw.add (continuous_const.mul ((polyCont P).pow 2))
    have hh := packet hc hcont P (collision_step hs hcont P hp)
    simpa only [Nat.cast_succ,add_mul,one_mul,add_assoc] using hh

/-- Each scale has total cost 2^(J+1) and contributes exactly one at the endpoint. -/
theorem scales {c : ℝ} (hc : 0 ≤ c) {J j n : ℕ} (hj : j ≤ J)
    (h : Claim c (n + j * (2 * 2^J)) (fun _ => 0) 0) :
    Claim c n (fun t => (V j t)/(2^J)) (j:ℝ) := by
  induction j generalizing n with
  | zero => simpa [V] using h
  | succ j ih =>
    let k : ℕ := 2^(J-j)
    have hk : 0 < k := by unfold k; positivity
    have hkj : k * 2^j = 2^J := by unfold k; rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hkr : (k:ℝ) * 2^j = 2^J := by exact_mod_cast hkj
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm,
      show (2:ℕ) * 2^J = k * (2 * 2^j) by rw [← hkj]; ring] at h
    have hs := ih (by omega) (n:=n+k*(2*2^j)) (by rw [show k * (2 * 2^j) = 2 * 2^J by
                                                        rw [← hkj]; ring] at h ⊢; exact h)
    have hcont : Continuous (fun t => V j t / (2^J)) := (VC j).div_const _
    have hh := copies (n:=n) hc hcont j (C (k:ℝ)⁻¹ * B j)
      ((natDegree_C_mul_le _ _).trans_lt (Bdeg j)) k hs
    have he : (j:ℝ) + (k:ℝ) * (C (k:ℝ)⁻¹ * B j).eval 0 = ↑(j+1) := by
      simp [Bzero, show (k:ℝ) ≠ 0 by positivity]
    have he' (t : ℝ) : V j t / 2^J + (k:ℝ) * ((C (k:ℝ)⁻¹ * B j).eval t)^2 =
                        V (j+1) t / 2^J := by
      rw [V, eval_mul, eval_C, ← hkr]
      field_simp
      ring
    simp_rw [he',he] at hh
    exact hh

/-- The hypothesis means c is an upper bound on endpoint fourth power over fourth energy. -/
def FourthBound (s : ℕ) (c : ℝ) : Prop :=
  ∀ f, Wave s f → ‖f 0‖^4 ≤ c * ∫ t in (0:ℝ)..1, ‖f t‖^4

theorem scale_lower {s J : ℕ} (hs : J * (2 * 2^J) ≤ s) {c : ℝ} (hc : 0 ≤ c)
    (h : FourthBound s c) :
    (J:ℝ)^3 * ((2:ℝ)^J)^2 ≤ 36*c := by
  by_cases hj : J = 0
  · simp only [hj, Nat.cast_zero, zero_pow (by decide : (3:ℕ) ≠ 0), zero_mul]
    positivity
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hc' : Claim c (n + J * (2 * 2^J)) (fun _ => 0) 0 := by
    rw [Nat.add_comm]
    intro f hf
    simpa only [Pot, mul_zero, add_zero, Complex.ofReal_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
      ← pow_mul, show (2:ℕ)*2=4 by decide] using h f hf
  have hz : Wave n (fun _ => 0) := ⟨fun _ => 0,fun _ => 0,by simp,by simp⟩
  have hh := scales hc (J:=J) le_rfl hc' (fun _ => 0) hz
  have hi :
      (∫ t in (0:ℝ)..1, Pot (‖(0:ℂ)‖^2) (V J t / 2^J)) =
      3 / ((2:ℝ)^J)^2 * (∫ t in (0:ℝ)..1, (V J t)^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Pot,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_add,div_pow]
    ring
  rw [hi, zero_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (energy J) (by positivity : (0:ℝ) ≤ 3 / ((2:ℝ)^J)^2)) hc)
  have hp : (0:ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero hj
  apply le_of_mul_le_mul_right _ hp
  field_simp at ht
  rw [le_div_iff₀ (by positivity)] at ht
  linarith only [ht]
end EMulti


namespace EMulti

theorem bracket {s : ℕ} (hs : 4 ≤ s) : ∃ j : ℕ,
    0 < j ∧ j * (2 * 2^j) ≤ s ∧ s ≤ 8 * j * 2^j := by
  have hex : ∃ j : ℕ, s < j * (2 * 2^j) :=
    ⟨s+1, by exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have h := Nat.find_spec hex
  have h2 : 2 ≤ Nat.find hex := by
    by_contra hn
    have hor : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
    rcases hor with H|H
    · rw [H] at h; simp at h
    · rw [H] at h; norm_num at h; omega
  let j := Nat.find hex - 1
  have hj : j+1 = Nat.find hex := by unfold j; omega
  have h1 : 0 < j := by omega
  refine ⟨j, h1, le_of_not_gt (Nat.find_min hex (m:=j) (by omega)), ?_⟩
  rw [←hj] at h
  refine h.le.trans ?_
  rw [pow_succ]
  calc
    _ ≤ (2*j) * (2 * (2^j * 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem constant_test {s : ℕ} (hs : 0 < s) {c : ℝ}
    (h : FourthBound s c) : 1 ≤ c := by
  let i : Fin s := ⟨0,hs⟩
  have hw : Wave s (fun _ => 1) := by
    refine ⟨fun j => if j = i then 1 else 0,fun _ => 0,by simp,fun t => ?_⟩
    simp
  have := h _ hw
  simpa using this

/-- Matching lower estimate at the critical exponent. The implicit constant
is made explicit and applies at every integer sparsity, including one. -/
theorem critical_lower {s : ℕ} (hs : 0 < s) {c : ℝ} (h : FourthBound s c) :
    (s:ℝ)^2 * Real.log (2*(s:ℝ)) ≤ 41472*c := by
  have hc := constant_test hs h
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hlog : 0 ≤ Real.log (2*s) := Real.log_nonneg (by linarith)
  by_cases hh : 4 ≤ s
  · obtain ⟨j,hj,hsmall,hlarge⟩ := bracket hh
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hupper : (s:ℝ) ≤ 8 * (j:ℝ) * 2^j := by exact_mod_cast hlarge
    have hll : Real.log (2*(s:ℝ)) ≤ 18*j := by
      apply (Real.log_le_log (by positivity)
        (show 2*(s:ℝ) ≤ 16*(j:ℝ)*2^j by linarith)).trans
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hx := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num),
        Real.log_le_sub_one_of_pos (show (0:ℝ) < j by positivity),
        mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ j), hj']
    have hC := scale_lower hsmall (by linarith : 0 ≤ c) h
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hupper 2) hll hlog
      (sq_nonneg _)).trans
    linarith only [hC]
  · have hm : (s:ℝ) ≤ 4 := by exact_mod_cast (by omega : s ≤ 4)
    have hll : Real.log (2*(s:ℝ)) ≤ 8 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hm 2) hll hlog
      (sq_nonneg _)).trans
    linarith

theorem critical_example (s : ℕ) (hs : 0 < s) :
    ∃ (a w : Fin s → ℂ), (∀ i, (w i).re = 0) ∧
      (s:ℝ)^2 * Real.log (2*(s:ℝ)) *
      (∫ t in (0:ℝ)..1, ‖∑ j, a j * Complex.exp (w j * (t:ℂ))‖^4) <
        41473 * ‖∑ j, a j‖^4 := by
  by_contra h
  let c : ℝ := (s:ℝ)^2 * Real.log (2*s) / 41473
  have hb : FourthBound s c := by
    intro f hf
    obtain ⟨a,w,hw,he⟩ := hf
    have h' := le_of_not_gt (fun hh => h ⟨a,w,hw,hh⟩)
    rw [he 0]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
    simp_rw [he]
    unfold c
    linarith only [h']
  have hlow := critical_lower hs hb
  have hpos : 0 < (s:ℝ)^2 * Real.log (2*s) := by
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
    exact mul_pos (by positivity) (Real.log_pos (by linarith))
  unfold c at hlow
  linarith

#print axioms critical_lower
#print axioms critical_example
end EMulti

