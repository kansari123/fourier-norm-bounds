import EMultiFinite
import EClaims
noncomputable section
open EPeak
namespace EMulti

/-- Switch to the real-frequency convention used for the upper bound. -/
theorem real_wave {s : ℕ} {f : ℝ → ℂ} (h : Wave s f) :
    ∃ (a : Fin s → ℂ) (v : Fin s → ℝ), f = Weighted.RealWave a v := by
  obtain ⟨a,w,hw,hf⟩ := h
  refine ⟨a,fun j => (w j).im,?_⟩
  have he (k) : Complex.I * ((w k).im : ℂ) = w k := by
    simpa [hw, mul_comm] using Complex.re_add_im (w k)
  funext t
  simp only [hf,Weighted.RealWave,he]

theorem sub_ratios {p r : ℝ} (hp : 2 < p) (hp4 : p < 4) (hr : p < r) :
    ∃ K : ℝ, 0<K ∧ ∀ s : ℕ, 0<s → ∃ (a : Fin s → ℂ) (v : Fin s → ℝ),
      let f := Weighted.RealWave a v
      0 < ‖f 0‖ ∧ 0 < lp r f ∧
      EPeak.B p s * lp p f ≤ K * ‖f 0‖ ∧
      EPeak.B p s ^ (1-p/r) * lp p f ≤ K * lp r f := by
  have hp' : 0 < p := by linarith
  have hr' : 0 < r := by linarith
  let L : ℝ := 128^(1/p)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2*L, by positivity, fun s hs => ?_⟩
  obtain ⟨f,hf,h0,hp1,hr1⟩ := sub_example hs hp.le hr
  obtain ⟨a,v,he⟩ := real_wave hf
  refine ⟨a,v,?_⟩
  rw [← he]
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hmass : 0 < mass r f := by
    apply pos_of_mul_pos_right (lt_trans (by positivity : (0:ℝ) < (1/2:ℝ)^r) hr1)
    positivity
  have hlp : 0 < lp r f := Real.rpow_pos_of_pos hmass _
  have h2 (x : ℝ) : ((s:ℝ)^2)^(1/x) = (s:ℝ)^(2/x) := by
    rw [← Real.rpow_natCast_mul hs'.le]
    congr 1
    push_cast
    ring
  have ha : EPeak.B p s * lp p f ≤ L := by
    have h := Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) (massPos f))
      hp1.le (show 0 ≤ 1 / p by positivity)
    rw [Real.mul_rpow (by positivity) (massPos _), h2] at h
    rw [EPeak.B, if_pos hp4]
    exact h
  have hb : 1/2 ≤ (s:ℝ)^(2/r) * lp r f := by
    have h := Real.rpow_le_rpow (by positivity) hr1.le (show 0 ≤ 1 / r by positivity)
    rw [Real.mul_rpow (by positivity) (massPos f),h2,
      ← Real.rpow_mul (by norm_num),mul_one_div,div_self hr'.ne',Real.rpow_one] at h
    exact h
  refine ⟨by linarith,hlp,ha.trans ?_,?_⟩
  · nlinarith only [hL,h0]
  · apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ)^(2/r) by positivity)
    rw [mul_right_comm, EPeak.B, if_pos hp4, ← Real.rpow_mul hs'.le,
      ← Real.rpow_add hs',show 2 / p * (1 - p / r) + 2 / r = 2 / p by field_simp; ring]
    rw [EPeak.B, if_pos hp4] at ha
    refine ha.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hb hL.le]
#print axioms sub_ratios


lemma B4_pow {s : ℕ} (hs : 0 < s) :
    (EPeak.B 4 s)^4 = (s:ℝ)^2 * Real.log (2*s) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hl : 0 ≤ Real.log (2*s) := Real.log_nonneg (by linarith)
  rw [EPeak.B,if_neg (lt_irrefl _),if_pos rfl,mul_pow,
    ← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast hl]
  norm_num

/-- Explicit endpoint ratio in the same normalization as the upper result. -/
theorem critical_ratio :
    ∃ K : ℝ, 0<K ∧ ∀ s : ℕ, 0<s → ∃ (a : Fin s → ℂ) (v : Fin s → ℝ),
      let f := Weighted.RealWave a v
      EPeak.B 4 s * lp 4 f < K * ‖f 0‖ := by
  refine ⟨15,by norm_num,fun s hs => ?_⟩
  obtain ⟨a,v,h⟩ := Weighted.critical_fourier s hs
  let f := Weighted.RealWave a v
  have h4 : lp 4 f ^ (4:ℕ) = ∫ t in (0:ℝ)..1, ‖f t‖^4 := by
    have he := lp_raise (show (0:ℝ) < (4:ℕ) by norm_num) f
    simp only [Real.rpow_natCast] at he
    norm_num at he
    exact he
  refine ⟨a,v,?_⟩
  change EPeak.B 4 s * lp 4 f < 15 * ‖f 0‖
  by_contra! hle
  have hu := pow_le_pow_left₀ (by positivity) hle 4
  rw [mul_pow,mul_pow,B4_pow hs,h4] at hu
  change (s:ℝ)^2 * Real.log (2*s) * (∫ t in (0:ℝ)..1, ‖f t‖^4) < 41473 * ‖f 0‖^4 at h
  linarith only [hu,h,pow_nonneg (norm_nonneg (f 0)) 4]

theorem norm_from_masses {s : ℕ} (hs : 0<s) {f : ℝ → ℂ} {r : ℝ} (hr : 4<r)
    (h : ((s:ℝ)^2 * Real.log (2*s))^(r-4) * mass 4 f ^ r ≤ finConst r * (mass r f)^4) :
    EPeak.B 4 s ^ (1-4/r) * lp 4 f ≤ finConst r ^ (1 / (4*r)) * lp r f := by
  have hr' : 0 < r := by linarith
  have hb := EPeak.Bnonneg 4 s (by exact_mod_cast hs)
  have hm : 0 ≤ mass 4 f := massPos _
  have hn : 0 ≤ mass r f := massPos _
  rw [← B4_pow hs] at h
  have hp := (finConst_pos r).le
  have g := Real.rpow_le_rpow (by positivity) h (show 0 ≤ 1/(4*r) by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),
     Real.mul_rpow hp (by positivity),
     ← Real.rpow_mul (by positivity),
     ← Real.rpow_natCast_mul hb, ← Real.rpow_mul hm, ← Real.rpow_natCast_mul hn] at g
  push_cast at g
  rw [show 4*((r-4)*(1/(4*r))) = 1-4/r by field_simp;ring,
      show r*(1/(4*r)) = 1/4 by field_simp; ring,
      show 4*(1/(4*r)) = 1/r by field_simp] at g
  exact g
#print axioms critical_ratio
#print axioms norm_from_masses
end EMulti

