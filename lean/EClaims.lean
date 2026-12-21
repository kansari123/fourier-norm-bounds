import ETransfer
import EPeakNorm
import EMulti

/-! Actual Fourier bounds conditional on the single weighted-operator
existence statement. The critical lower and impossibility results at the
end are unconditional and independent of that statement. -/
namespace Weighted
open EPeak Set
noncomputable section

def RealWave {s : ℕ} (a : Fin s → ℂ) (v : Fin s → ℝ) (x : ℝ) : ℂ :=
  ∑ k, a k * Complex.exp (Complex.I * (v k:ℂ) * (x:ℂ))

lemma rescale {s : ℕ} {C : ℝ} (hs : 0 < s) (hc : 0<C)
    (h : Certificate s C) (a : Fin s → ℂ) (v : Fin s → ℝ) (d x : ℝ) :
    EPeak.Weighted s (4*C) (fun t => RealWave a v (d*t+x)) := by
  let w k := Complex.I * ((d * v k:ℝ):ℂ)
  let b k := a k * Complex.exp (Complex.I * (v k:ℂ) * (x:ℂ))
  have hw (k) : (w k).re = 0 := by simp [w]
  have he : (fun t => RealWave a v (d*t+x)) = signal b w := by
    ext1 t
    unfold signal RealWave
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold b w
    rw [mul_assoc (a j), ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he]
  exact endpoint_bound hs hc h b w hw

def Family : Prop := ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → Certificate s C

theorem all_peaks (polys : Family) {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ), 0 < s → ∀ (a : Fin s → ℂ) (v : Fin s → ℝ),
      ∀ x ∈ Icc (0:ℝ) 1, ‖RealWave a v x‖ ≤ K * B p s * lp p (RealWave a v) := by
  obtain ⟨C,hC,h⟩ := polys
  obtain ⟨D,hD,hd⟩ := EPeak.uniform hp (show 0 < 4*C by positivity)
  refine ⟨D,hD,fun s hs a v => hd s hs _ ?_ (rescale hs hC (h s hs) a v)⟩
  unfold RealWave
  fun_prop

theorem all_pairs (polys : Family) {p r : ℝ} (hp : 2 < p) (hr : p < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ), 0 < s → ∀ (a : Fin s → ℂ) (v : Fin s → ℝ),
      lp r (RealWave a v) ≤ K * (B p s)^(1 - p/r) * lp p (RealWave a v) := by
  obtain ⟨C,hC,h⟩ := polys
  obtain ⟨D,hD,hd⟩ := EPeak.finite hp hr (show 0 < 4*C by positivity)
  refine ⟨D,hD,fun s hs a v => hd s hs _ ?_ (rescale hs hC (h s hs) a v)⟩
  unfold RealWave
  fun_prop

theorem critical_fourier (s : ℕ) (hs : 0 < s) :
    ∃ (a : Fin s → ℂ) (v : Fin s → ℝ),
      (s:ℝ)^2 * Real.log (2*(s:ℝ)) *
      (∫ t in (0:ℝ)..1, ‖RealWave a v t‖^4) < 41473 * ‖RealWave a v 0‖^4 := by
  obtain ⟨a,w,hw,h⟩ := EMulti.critical_example s hs
  refine ⟨a, fun k => (w k).im, ?_⟩
  have he (k) : Complex.I * ((w k).im:ℂ) = w k := by
    simpa [hw, mul_comm] using Complex.re_add_im (w k)
  simpa only [RealWave, he, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using h


/-- There is no universal constant-times-root-s fourth-norm bound, even
for evaluation at a single endpoint. -/
theorem no_root_s (K : ℝ) :
    ∃ (s : ℕ) (_hs : 0<s) (a : Fin s → ℂ) (v : Fin s → ℝ),
      K * Real.sqrt s * lp 4 (RealWave a v) < ‖RealWave a v 0‖ := by
  obtain ⟨s,hs⟩ := exists_nat_gt (Real.exp (41473*K^4))
  have hsn : 0 < (s:ℝ) := (Real.exp_pos _).trans hs
  have hsp : 0 < s := by exact_mod_cast hsn
  have hl : 41473*K^4 < Real.log (2*s) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    linarith
  obtain ⟨a,v,h⟩ := critical_fourier s hsp
  refine ⟨s,hsp,a,v,?_⟩
  by_contra! hh
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hh 4
  have he : lp 4 (RealWave a v) ^ (4:ℕ) = ∫ t in (0:ℝ)..1, ‖RealWave a v t‖^4 := by
    have aux := lp_raise (show (0:ℝ) < (4:ℕ) by norm_num) (RealWave a v)
    simp only [Real.rpow_natCast] at aux
    norm_num at aux
    exact aux

  have hsq : (Real.sqrt s)^4 = (s:ℝ)^2 := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt hsn.le]
  rw [mul_pow, mul_pow, hsq] at h4
  rw [← he] at h
  linarith only [h, h4, mul_le_mul_of_nonneg_right hl.le
    (show (0:ℝ) ≤ (s:ℝ)^2 * lp 4 (RealWave a v) ^ (4:ℕ) by positivity)]

#print axioms all_peaks
#print axioms all_pairs
#print axioms critical_fourier
#print axioms no_root_s
end
end Weighted
