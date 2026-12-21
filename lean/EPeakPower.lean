import EPeakGreedy
open Real MeasureTheory Set
noncomputable section
namespace EPeak

lemma mgf_moment {p : ℝ} (hp : 2 < p) (x : ℝ) :
    |x| ^ p ≤ p ^ p * M x := by
  have hp0 : 0 < p := by linarith
  have h1 : |x| / p ≤ Real.exp (|x| / p) := by linarith [Real.add_one_le_exp (|x|/p)]
  have h2 := Real.rpow_le_rpow (by positivity) h1 hp0.le
  rw [Real.div_rpow (by positivity) hp0.le, ← Real.exp_mul, div_mul_cancel₀ _ hp0.ne',
    div_le_iff₀ (by positivity), mul_comm] at h2
  apply h2.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold M
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h]
  exact le_add_of_nonneg_left (exp_pos _).le

lemma p_moment {p n : ℝ} (hp : 2 < p) (hn : 0 < n) (x z : ℝ) (hz : |z| ≤ 1) :
    |x| ^ p ≤ (3 * √n)^p * (p^p * M ((x - n*z)/(2*√n)) + (√n)^p * z^2) := by
  have hp0 : 0 < p := by linarith
  let u := (x - n*z)/(2*√n)
  have he : x = 2*√n * u + √n * (√n * z) := by
    unfold u
    rw [mul_div_cancel₀ _ (by positivity), ← mul_assoc, Real.mul_self_sqrt hn.le]
    ring
  let a := max |u| |√n * z|
  have h1 : |x| ≤ 3*√n*a := by
    have H := abs_add_le (2 * √n * u) (√n * (√n*z))
    rw [← he, abs_mul, abs_mul (√n), abs_of_nonneg (by positivity : 0 ≤ 2 * √n),
      abs_of_nonneg (Real.sqrt_nonneg _)] at H
    have h1a : |u| ≤ a := le_max_left _ _
    have h1b : |√n*z| ≤ a := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_left h1a (Real.sqrt_nonneg n),
      mul_le_mul_of_nonneg_left h1b (Real.sqrt_nonneg n)]
  have ha : 0 ≤ a := le_trans (abs_nonneg _) (le_max_left _ _)
  refine (Real.rpow_le_rpow (by positivity) h1 hp0.le).trans ?_
  rw [Real.mul_rpow (by positivity) ha]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |√n*z| |u| with h|h
  · rw [show a = |u| from max_eq_left h]
    exact (mgf_moment hp u).trans (le_add_of_nonneg_right (by positivity))
  rw [show a = |√n*z| from max_eq_right h, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.mul_rpow (by positivity) (by positivity)]
  have hz2 := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg z) hz
    (by norm_num : (0:ℝ) ≤ 2) hp.le
  rw [Real.rpow_two, sq_abs] at hz2
  apply le_add_of_nonneg_of_le (by unfold M; positivity)
  exact mul_le_mul_of_nonneg_left hz2 (by positivity)

def coefP (p : ℝ) := 3^p * (p^p * (exp 1 * 2) + 1)

lemma coefPpos {p : ℝ} (hp : 2 < p) : 0 < coefP p := by
  have : 0 < p := by linarith
  unfold coefP; positivity


theorem grid_spike {p : ℝ} (hp : 2 < p) {n : ℕ} (hn : 0 < n) :
    ∃ f : ℝ → ℂ, Continuous f ∧ EMulti.Wave (n*2) f ∧
     (∀ t ∈ Icc 0 (1/(6*(√(n:ℝ))^p)), (n:ℝ)/2 ≤ ‖f t‖) ∧
     (∫ t in (0:ℝ)..1, ‖f t‖^p) ≤ coefP p * (√(n:ℝ))^p := by
  have hp0 : 0 < p := by linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs1 : 1 ≤ √(n:ℝ) := by simpa using Real.sqrt_le_sqrt hn1
  have hsp : 1 ≤ (√(n:ℝ))^p := Real.one_le_rpow hs1 hp0.le
  let N : ℕ := ⌈(√(n:ℝ))^p⌉₊
  have hN1 : (√(n:ℝ))^p ≤ (N:ℝ) := Nat.le_ceil _
  have hN : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  have hN2 : (N:ℝ) ≤ 2*(√(n:ℝ))^p :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (√(n:ℝ))^p)).le.trans (by linarith)
  obtain ⟨g,hg,hw,hpeak,hi⟩ := greedy hN hn1 n
  refine ⟨fun t => (g t : ℂ), by fun_prop, hw, ?_, ?_⟩
  · intro t ht
    have hstep := one_div_le_one_div_of_le
      (by positivity : 0 < (3:ℝ) * N) (show 3*(N:ℝ) ≤ 6*(√(n:ℝ))^p by linarith)
    exact (hpeak t ⟨ht.1,ht.2.trans hstep⟩).trans
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using le_abs_self (g t))
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [div_self hn0.ne'] at hi
  let u (t : ℝ) := (g t - n * mv N t) / (2*√(n:ℝ))
  let v (t : ℝ) := p^p * M (u t)
  let w (t : ℝ) := (√(n:ℝ))^p * (mv N t)^2
  have hv : Continuous v := by have := mv_cont N; unfold v u M; fun_prop
  have hw : Continuous w := by have := mv_cont N; unfold w; fun_prop
  have hvi := hv.intervalIntegrable (μ := volume) 0 1
  have hwi := hw.intervalIntegrable (μ := volume) 0 1
  have ha := intervalIntegral.integral_mono_on zero_le_one
    ((hg.abs.rpow_const (p := p) (fun _ => .inr hp0.le)).intervalIntegrable (μ := volume) 0 1)
    ((Continuous.mul (continuous_const (y := (3*√(n:ℝ))^p)) (hv.add hw)).intervalIntegrable 0 1)
    (fun t _ => p_moment hp hn0 (g t) (mv N t) (mv_bound N t))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hvi hwi] at ha
  have ha1 : (∫ t in (0:ℝ)..1, v t) ≤ p^p * (exp 1 * 2) := by
    unfold v
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  have ha2 : (∫ t in (0:ℝ)..1, w t) ≤ 1 := by
    unfold w
    rw [intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (mv_square hN) (by positivity : 0 ≤ (√(n:ℝ))^p)).trans
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hN1
  refine ha.trans ((mul_le_mul_of_nonneg_left (add_le_add ha1 ha2) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), coefP]
  ring


lemma wave_pad {m s : ℕ} (hle : m ≤ s) {f : ℝ → ℂ} (hf : EMulti.Wave m f) :
    EMulti.Wave s f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h0 : EMulti.Wave k (fun _ => 0) := ⟨fun _ => 0,fun _ => 0, by simp, by simp⟩
  simpa using wave_add hf h0

theorem super_example {p : ℝ} (hp : 2 < p) {s : ℕ} (hs : 0 < s) :
    ∃ f : ℝ → ℂ, Continuous f ∧ EMulti.Wave s f ∧
     (∀ t ∈ Icc 0 (1/(6*(√(s:ℝ))^p)), (s:ℝ)/6 ≤ ‖f t‖) ∧
     (∫ t in (0:ℝ)..1, ‖f t‖^p) ≤ (coefP p + 1) * (√(s:ℝ))^p := by
  have hp0 : 0 < p := by linarith
  by_cases hs2 : 2 ≤ s
  · obtain ⟨f,hf,hw,hg,hi⟩ := grid_spike hp (show 0 < s / 2 by omega)
    have h1 : ((s/2:ℕ):ℝ) ≤ s := by exact_mod_cast (show s / 2 ≤ s by omega)
    have h2 : (s:ℝ) ≤ 3*((s/2:ℕ):ℝ) := by exact_mod_cast (show s ≤ 3 * (s / 2) by omega)
    have h3 := Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h1) hp0.le
    refine ⟨f,hf,wave_pad (by omega) hw, ?_, ?_⟩
    · intro t ht
      have hstep := one_div_le_one_div_of_le
        (by have : 0 < s / 2 := Nat.div_pos hs2 (by norm_num)
            positivity : 0 < 6 * (√((s/2:ℕ):ℝ))^p)
        (mul_le_mul_of_nonneg_left h3 (by norm_num))
      exact le_trans (by linarith : (s:ℝ) / 6 ≤ ((s/2:ℕ):ℝ) / 2)
        (hg t ⟨ht.1,ht.2.trans hstep⟩)
    exact hi.trans (mul_le_mul (by linarith) h3 (by positivity) (by have := coefPpos hp; positivity))
  have h1 : s = 1 := by omega
  subst s
  refine ⟨fun _ => 1,continuous_const, ⟨fun _ => 1,fun _ => 0,by simp,by simp⟩,
    fun _ _ => by norm_num, ?_⟩
  simpa using (coefPpos hp).le

lemma finite_width {f : ℝ → ℂ} (hf : Continuous f)
    {r b d : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hd : 0 < d) (hd1 : d ≤ 1)
    (h : ∀ t ∈ Icc 0 d, b ≤ ‖f t‖) :
    d ^ (1/r) * b ≤ lp r f := by
  have hcont := hf.norm.rpow_const (p := r) (fun _ => .inr hr.le)
  have hi := intervalIntegral.integral_mono_on hd.le
    (intervalIntegrable_const (μ := volume) (c := b^r))
    (hcont.intervalIntegrable 0 d)
    (fun t ht => Real.rpow_le_rpow hb (h t ht) hr.le)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
  have hh := hi.trans (intervalIntegral.integral_mono_interval le_rfl hd.le hd1
    (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) r))
    (hcont.intervalIntegrable 0 1))
  have hle := Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ 1/r)
  rw [Real.mul_rpow hd.le (by positivity), one_div, Real.rpow_rpow_inv hb hr.ne'] at hle
  simpa [lp,one_div] using hle


/-- Explicit matching supercritical orders, with one witness giving the peak
bound and every finite output exponent. -/
theorem supercritical {p : ℝ} (hp : 4 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : ℕ), 0 < s →
    ∃ f, EMulti.Wave s f ∧ 0 < ‖f 0‖ ∧
      B p s * lp p f ≤ D * ‖f 0‖ ∧
      ∀ r : ℝ, p < r → (B p s)^(1-p/r) * lp p f ≤
        D * 6^(1/r) * lp r f := by
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hc := coefPpos hp2
  let d := (coefP p + 1) ^ (1/p)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨6 * d, by positivity, fun s hs => ?_⟩
  obtain ⟨f,hf,hw,hg,hi⟩ := super_example hp2 hs
  have h0 : (0:ℝ) < s := by exact_mod_cast hs
  have h1s : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hb : B p s = √(s:ℝ) := by
    rw [B, if_neg (by linarith), if_neg (by linarith), sqrt_eq_rpow]
  have hpeak := hg 0 ⟨le_rfl, by positivity⟩
  have hhi : lp p f ≤ d * √(s:ℝ) := by
    have h0i := intervalIntegral.integral_nonneg_of_forall (μ := volume)
      (f := fun t => ‖f t‖^p) (zero_le_one : (0:ℝ) ≤ 1)
      (fun t => Real.rpow_nonneg (norm_nonneg _) p)
    apply (Real.rpow_le_rpow h0i hi (by positivity : 0 ≤ 1/p)).trans_eq
    unfold d
    rw [Real.mul_rpow (by positivity) (by positivity),one_div,
      Real.rpow_rpow_inv (sqrt_nonneg _) hp0.ne']
  refine ⟨f,hw, lt_of_lt_of_le (by positivity) hpeak, ?_, ?_⟩
  · rw [hb]
    refine (mul_le_mul_of_nonneg_left hhi (sqrt_nonneg _)).trans ?_
    rw [mul_left_comm, Real.mul_self_sqrt h0.le]
    linarith [mul_le_mul_of_nonneg_left hpeak hd.le]
  intro r hr
  have hr0 := hp0.trans hr
  have h1root : 1 ≤ √(s:ℝ) := by simpa using Real.sqrt_le_sqrt h1s
  have hm : 1 ≤ (√(s:ℝ))^p := Real.one_le_rpow h1root hp0.le
  have hl := finite_width hf hr0 (by positivity : 0 ≤ (s:ℝ)/6)
    (by positivity) (div_le_one_of_le₀ (by linarith : 1 ≤ 6*(√(s:ℝ))^p) (by positivity)) hg
  rw [hb]
  refine (mul_le_mul_of_nonneg_left hhi
      (by positivity : 0 ≤ (√(s:ℝ))^(1-p/r))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 6*d*(6:ℝ)^(1/r)))
  rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.div_rpow (by positivity)
    (by positivity), Real.one_rpow, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul (by positivity), show p*(1/r) = p/r by ring]
  have hsr : 0 < √(s:ℝ) := by positivity
  have hpr : 0 < (√(s:ℝ))^(p/r) := by positivity
  have hrr : 0 < (6:ℝ)^(1/r) := by positivity
  apply le_of_eq
  field_simp [hpr.ne',hrr.ne']
  rw [mul_left_comm (√(s:ℝ)) d (√(s:ℝ)), Real.mul_self_sqrt h0.le]
  ring

#print axioms EPeak.supercritical
end EPeak
end

