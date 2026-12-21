import EPeak

noncomputable section
open MeasureTheory Set
namespace EPeak

lemma lp_raise {p : ℝ} (hp : 0 < p) (f : ℝ → ℂ) :
    lp p f ^ p = ∫ t in (0:ℝ)..1, ‖f t‖ ^ p := by
  rw [lp, one_div, Real.rpow_inv_rpow _ hp.ne']
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun t => Real.rpow_nonneg (norm_nonneg _) _)

lemma interp {p r A : ℝ} (hp : 0 < p) (hr : p < r) (ha : 0 ≤ A)
    {f : ℝ → ℂ} (hf : Continuous f)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ A * lp p f) :
    lp r f ≤ A ^ (1 - p/r) * lp p f := by
  have hr0 : 0 < r := hp.trans hr
  have hl := lp_nonneg p f
  have hrp := sub_pos.mpr hr
  have hg := (hf.norm.rpow_const (p := p)
    (fun _ => .inr hp.le)).intervalIntegrable (μ := volume) 0 1
  have hh := (hf.norm.rpow_const (p := r)
    (fun _ => .inr hr0.le)).intervalIntegrable (μ := volume) 0 1
  have hmg : IntervalIntegrable (fun t => (A * lp p f)^(r-p) * ‖f t‖ ^ p) volume 0 1 :=
    hg.const_mul _
  have h0 := intervalIntegral.integral_mono_on zero_le_one hh hmg
    (fun t ht => by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) (h t ht) hrp.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg (f t)) p)
      rwa [← Real.rpow_add_of_nonneg (norm_nonneg _) hrp.le hp.le, sub_add_cancel] at h2)
  rw [intervalIntegral.integral_const_mul, ← lp_raise hp,
    Real.mul_rpow ha hl, mul_assoc, ← Real.rpow_add_of_nonneg hl hrp.le hp.le,
    sub_add_cancel] at h0
  rw [show lp r f = (lp r f ^ r) ^ r⁻¹ from
    (Real.rpow_rpow_inv (lp_nonneg r f) hr0.ne').symm]
  have hu : 0 ≤ lp r f ^ r := Real.rpow_nonneg (lp_nonneg r f) r
  rw [lp_raise hr0] at hu ⊢
  refine (Real.rpow_le_rpow hu h0 (by positivity : 0 ≤ r⁻¹)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv hl hr0.ne',
    ← Real.rpow_mul ha, show (r-p) * r⁻¹ = 1 - p/r by field_simp]


/-- From any observation point one can always fit a half-length interval
inside [0,1]. -/
lemma half {p : ℝ} (hp : 0 < p) {f : ℝ → ℂ} (hf : Continuous f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ d : ℝ, lp p (fun t => f (d*t+x)) ≤ 2 ^ (1/p) * lp p f := by
  have hg := (hf.norm.rpow_const (p := p)
    (fun _ => .inr hp.le)).intervalIntegrable (μ := volume) 0 1
  have h0 : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun t => ‖f t‖ ^ p :=
    Filter.Eventually.of_forall (fun t => Real.rpow_nonneg (norm_nonneg _) p)
  have hn : 0 ≤ ∫ t in (0:ℝ)..1, ‖f t‖ ^ p :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun t => Real.rpow_nonneg (norm_nonneg _) _)
  have hh : ∃ d : ℝ, (∫ t in (0:ℝ)..1, ‖f (d*t+x)‖ ^ p) ≤
      2 * ∫ t in (0:ℝ)..1, ‖f t‖ ^ p := by
    obtain ⟨hx0, hx1⟩ := hx
    rcases le_total x (1/2) with h|h
    · refine ⟨1/2, ?_⟩
      rw [intervalIntegral.integral_comp_mul_add (fun t => ‖f t‖ ^ p)
        (by norm_num : (1/2 : ℝ) ≠ 0) x]
      norm_num
      refine intervalIntegral.integral_mono_interval hx0
        ?_ ?_ h0 hg <;> linarith
    · refine ⟨-(1/2), ?_⟩
      rw [intervalIntegral.integral_comp_mul_add (fun t => ‖f t‖ ^ p)
        (by norm_num : (-(1/2) : ℝ) ≠ 0) x, intervalIntegral.integral_symm (b := -(1/2)*0+x)]
      norm_num
      refine intervalIntegral.integral_mono_interval
        ?_ ?_ hx1 h0 hg <;> linarith
  obtain ⟨d,hd⟩ := hh
  refine ⟨d, ?_⟩
  unfold lp
  rw [← Real.mul_rpow (by norm_num) hn]
  exact Real.rpow_le_rpow (intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun t => Real.rpow_nonneg (norm_nonneg _) p)) hd (by positivity)


/-- Pointwise upper bound on the full closed interval. Assumes the same
weighted inequality for the affine transforms; Fourier classes are closed
under these transforms. -/
theorem uniform {p C : ℝ} (hp : 2 < p) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : ℕ) (_hs : 0 < s) (f : ℝ → ℂ),
      Continuous f → (∀ d x : ℝ, Weighted s C (fun t => f (d*t+x))) →
      ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ D * B p s * lp p f := by
  obtain ⟨K,hK,h⟩ := endpoint hp hC
  refine ⟨K * 2 ^ (1/p), by positivity, fun s hs f hf hw x hx => ?_⟩
  obtain ⟨d,hd⟩ := half (p := p) (by linarith) hf hx
  have h1 := h s hs _ (by fun_prop) (hw d x)
  simp only [mul_zero, zero_add] at h1
  have hB := Bnonneg p s (by exact_mod_cast hs)
  exact h1.trans ((mul_le_mul_of_nonneg_left hd (show 0 ≤ K * B p s by positivity)).trans_eq
    (by ring))

theorem finite {p r C : ℝ} (hp : 2 < p) (hr : p < r) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : ℕ) (_hs : 0 < s) (f : ℝ → ℂ),
      Continuous f → (∀ d x : ℝ, Weighted s C (fun t => f (d*t+x))) →
      lp r f ≤ D * (B p s)^(1 - p/r) * lp p f := by
  obtain ⟨K,hK,h⟩ := uniform hp hC
  refine ⟨K ^ (1 - p/r), by positivity, fun s hs f hf hw => ?_⟩
  have hB := Bnonneg p s (by exact_mod_cast hs)
  rw [← Real.mul_rpow hK.le hB]
  exact interp (by linarith) hr (by positivity) hf (h s hs f hf hw)

#check EPeak.uniform
#check EPeak.finite
end EPeak
end

