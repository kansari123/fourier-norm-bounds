import EMulti
noncomputable section
namespace EMulti
open Polynomial Filter Topology

/-- Highest dyadic spike covered by the s-frequency budget -/
theorem budget {s : ℕ} (hs : 2 ≤ s) :
    ∃ j : ℕ, 2 * 2^j ≤ s ∧ s ≤ 4 * 2^j := by
  have hex : ∃ j : ℕ, s < 2 * 2^j :=
    ⟨s, by have : s < 2^s := Nat.lt_pow_self (by decide); omega⟩
  have h := Nat.find_spec hex
  have h1 : 0 < Nat.find hex := by
    by_contra hn
    rw [show Nat.find hex = 0 by omega] at h
    norm_num at h
    omega
  let j := Nat.find hex - 1
  have hj : j+1 = Nat.find hex := by unfold j; omega
  refine ⟨j, le_of_not_gt (Nat.find_min hex (m:=j) (by omega)), ?_⟩
  rw [←hj,pow_succ] at h
  omega

def mass (p : ℝ) (f : ℝ → ℂ) : ℝ := ∫ t in (0:ℝ)..1, ‖f t‖^p

theorem massPos {p : ℝ} (f : ℝ → ℂ) : 0 ≤ mass p f :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity

theorem massCont {G : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry G))
    {p : ℝ} (hp : 0 < p) : Continuous (fun ε => mass p (G ε)) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun ε t => ‖G ε t‖^p) (hg.norm.rpow_const fun _ => Or.inr hp.le) 0 1

theorem Bnear (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1 - (B j).eval t ≤ ((2:ℝ)^j)^2*t := by
  have ht0 := ht.1
  induction j with
  | zero => simpa [B]
  | succ j ih =>
    have ht' : 1 - ((T j).eval t)^2 ≤ ((2:ℝ)^j)^2*t*2 := by
      rw [← spike_id]
      apply mul_le_mul _ (by linarith [ht.1] : 2-t ≤ 2) (by linarith [ht.2]) (by positivity)
      apply mul_le_mul_of_nonneg_right _ ht.1
      exact mul_le_of_le_one_right (by positivity) (Ble j ht)
    rw [B, eval_mul, eval_pow, pow_succ (2:ℝ) j]
    have hu : 1 - ((T j).eval t)^2 ≥ 0 := by
      rw [←spike_id]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Bpos j t)) ht.1) (by linarith [ht.2])
    have hx := mul_le_of_le_one_left hu (Ble j ht)
    linarith only [hx, ht', ih, show 0 ≤ ((2:ℝ)^j)^2*t by positivity]

def Spike (j : ℕ) (t : ℝ) : ℂ := ↑((B j).eval t)

theorem normSpike (j : ℕ) (t : ℝ) : ‖Spike j t‖ = (B j).eval t := by
  rw [Spike,Complex.norm_real,Real.norm_of_nonneg (Bpos j t)]

theorem continuousSpike (j : ℕ) : Continuous (Spike j) := Complex.continuous_ofReal.comp (polyCont _)

theorem spike_small (j : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    mass p (Spike j) ≤ 4 / ((2:ℝ)^j)^2 := by
  apply le_trans _ (spike_mass j)
  apply intervalIntegral.integral_mono_on zero_le_one
    (((continuousSpike j).norm.rpow_const (p:=p) (fun _ => Or.inr (by linarith))).intervalIntegrable _ _)
    (((polyCont (B j)).pow 2).intervalIntegrable _ _)
  intro t ht
  rw [normSpike, ← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp (Bpos j t) (Ble j ht) hp (by intro _ h; linarith)


theorem spike_large (j : ℕ) {r : ℝ} (hr : 0 < r) :
    (1/2:ℝ)^r / (2*((2:ℝ)^j)^2) ≤ mass r (Spike j) := by
  let U : ℝ := 1 / (2*((2:ℝ)^j)^2)
  have h0 : 0 ≤ U := by unfold U; positivity
  have h1 : U ≤ 1 := by
    unfold U
    apply div_le_one_of_le₀ _ (by positivity)
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2^j from one_le_pow₀ (by norm_num)) (n:=2)]
  have hlow : (∫ _t in (0:ℝ)..U, (1/2:ℝ)^r) ≤
      ∫ t in (0:ℝ)..U, ‖Spike j t‖^r := by
    apply intervalIntegral.integral_mono_on h0 intervalIntegrable_const
      (((continuousSpike j).norm.rpow_const (p:=r) (fun _ => Or.inr hr.le)).intervalIntegrable _ _)
    intro t ht
    apply Real.rpow_le_rpow (by norm_num) _ hr.le
    rw [normSpike]
    have h2 := (le_div_iff₀ (by positivity : (0:ℝ) < 2*((2:ℝ)^j)^2)).mp ht.2
    linarith only [h2,Bnear j (t:=t) ⟨ht.1, ht.2.trans h1⟩]
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hlow
  have hnn : 0 ≤ ∫ t in U..(1:ℝ), ‖Spike j t‖^r :=
    intervalIntegral.integral_nonneg h1 (fun _ _ => by positivity)
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (((continuousSpike j).norm.rpow_const (p:=r) (fun _ => Or.inr hr.le)).intervalIntegrable
      (μ:=MeasureTheory.volume) 0 U)
    (((continuousSpike j).norm.rpow_const (p:=r) (fun _ => Or.inr hr.le)).intervalIntegrable U 1)
  unfold mass
  unfold U at hlow hnn ha
  rw [div_mul_eq_mul_div, one_mul] at hlow
  linarith only [hlow,hnn,ha]

/-- For all s and every 2 ≤ p < r this gives the lower ratio s^(2/p−2/r)
up to a constant, sharp below 4, and an endpoint ratio s^(2/p). -/
theorem sub_example {s : ℕ} (hs : 0 < s) {p r : ℝ} (hp : 2 ≤ p) (hr : p < r) :
    ∃ f, Wave s f ∧ 1/2 < ‖f 0‖ ∧ (s:ℝ)^2 * mass p f < 128 ∧
      (1/2:ℝ)^r < (s:ℝ)^2 * mass r f := by
  have hr' : 0 < r := by linarith
  have hp' : 0 < p := by linarith
  by_cases h2 : 2 ≤ s
  · obtain ⟨j,hj1,hj2⟩ := budget h2
    obtain ⟨G,hg,h0,hw⟩ := polyPath (B j) ((Bdeg j).trans_le hj1)
    have he : G 0 = Spike j := funext h0
    have h1 : 1/2 < ‖G 0 0‖ := by rw [he, normSpike, Bzero]; norm_num
    have h3 : (s:ℝ)^2 * mass p (G 0) < 128 := by
      rw [he]
      apply lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (show (s:ℝ) ≤ 4 * 2^j by exact_mod_cast hj2) 2) (spike_small j hp)
        (massPos _) (by positivity))
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith only [show 0 < ((2:ℝ)^j)^2 by positivity]
    have h4 : (1/2:ℝ)^r < (s:ℝ)^2 * mass r (G 0) := by
      rw [he]
      apply lt_of_lt_of_le _ (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (show 2 * 2^j ≤ (s:ℝ) by exact_mod_cast hj1) 2)
        (spike_large j hr') (by positivity) (by positivity))
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
      linarith only [show 0 < (1/2:ℝ)^r * ((2:ℝ)^j)^2 by positivity]
    have a1 : Continuous (fun ε => ‖G ε 0‖) :=
      (hg.comp (continuous_id.prodMk continuous_const)).norm
    have a2 : Continuous (fun ε => (s:ℝ)^2 * mass p (G ε)) :=
      continuous_const.mul (massCont hg hp')
    have a3 : Continuous (fun ε => (s:ℝ)^2 * mass r (G ε)) :=
      continuous_const.mul (massCont hg hr')
    have hh : ∀ᶠ ε in 𝓝[≠] (0:ℝ), 1/2 < ‖G ε 0‖ ∧ (s:ℝ)^2 * mass p (G ε) < 128 ∧
        (1/2:ℝ)^r < (s:ℝ)^2 * mass r (G ε) ∧ ε ≠ 0 := by
      filter_upwards [((a1.tendsto 0).eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds,
        ((a2.tendsto 0).eventually (gt_mem_nhds h3)).filter_mono nhdsWithin_le_nhds,
        ((a3.tendsto 0).eventually (lt_mem_nhds h4)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with ε hε1 hε2 hε3 hε0
      exact ⟨hε1,hε2,hε3,hε0⟩
    obtain ⟨ε,hε1,hε2,hε3,hε0⟩ := hh.exists
    exact ⟨G ε, hw ε hε0, hε1,hε2,hε3⟩
  · have : s = 1 := by omega
    subst s
    refine ⟨fun _ => 1,⟨fun _ => 1,fun _ => 0,by simp,by simp⟩,?_⟩
    simp [mass]
    have hq := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hr'
    norm_num at *
    assumption

#print axioms sub_example
end EMulti
