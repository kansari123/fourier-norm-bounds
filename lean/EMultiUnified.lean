import EMultiNorm
import EPeakPower
import PacketMoment
import Bundle

/-! Unconditional matching examples at every input and output exponent. -/
noncomputable section
namespace EMulti
open EPeak

/-- Positive mass at one exponent implies positive mass at any other for
these continuous signals. -/
lemma pos_lp {p r : ℝ} (hp : 0 < p) (hr : 0 < r) {f : ℝ → ℂ} (hf : Continuous f)
    (h : 0 < lp r f) : 0 < lp p f := by
  have he : ∃ t ∈ Set.Icc (0:ℝ) 1, 0 < ‖f t‖ := by
    by_contra! hn
    have hh : (∫ t in (0:ℝ)..1, ‖f t‖ ^ r) = 0 := by
      calc
        _ = ∫ _t in (0:ℝ)..1, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          change ‖f t‖ ^ r = 0
          rw [le_antisymm (hn t ht) (norm_nonneg _), Real.zero_rpow hr.ne']
        _ = 0 := by simp
    rw [EPeak.lp, hh, Real.zero_rpow (by positivity : 1/r ≠ 0)] at h
    exact lt_irrefl _ h
  obtain ⟨t,ht,ht'⟩ := he
  have ha : 0 < mass p f := intervalIntegral.integral_pos zero_lt_one
    (hf.norm.rpow_const (p:=p) fun _ => Or.inr hp.le).continuousOn (fun _ _ => by positivity)
      ⟨t, ht, Real.rpow_pos_of_pos ht' p⟩
  exact Real.rpow_pos_of_pos ha _

lemma lp_at_zero {p : ℝ} (hp : 0 < p) {f : ℝ → ℂ} (hf : Continuous f) (h : 0 < ‖f 0‖) :
    0 < lp p f := by
  have ha : 0 < mass p f := intervalIntegral.integral_pos zero_lt_one
    (hf.norm.rpow_const (p:=p) fun _ => Or.inr hp.le).continuousOn (fun _ _ => by positivity)
      ⟨0, ⟨le_rfl,zero_le_one⟩, Real.rpow_pos_of_pos h p⟩
  exact Real.rpow_pos_of_pos ha _

theorem critical_finite {r : ℝ} (hr : 4 < r) {s : ℕ} (hs : 4 ≤ s) :
    ∃ f, Wave s f ∧ 0 < lp 4 f ∧
    EPeak.B 4 s ^ (1-4/r) * lp 4 f ≤ finConst r ^ (1 / (4*r)) * lp r f := by
  have hr0 : 0 < r := by linarith
  have sol : ∀ J N : ℕ, J*(2*2^J) ≤ s → 4^J ≤ N → 0<J →
        ∃ f, Wave s f ∧ mass 4 f ≤ 40000*(J:ℝ)/((2:ℝ)^J)^2 + 16*(J:ℝ)^4/N ∧
        ((J:ℝ)/4)^r/(32*N) ≤ mass r f := by
    intro J N hj hN hj0
    have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
    obtain ⟨g,hg,hpeak,hm⟩ := Bundle.critical hj hN
    exact Packet.approx hg hr0 (Packet.removeMean hj0 hN0 (Packet.cont hg) hm)
      (Packet.aligned hj0 hN0 (Packet.cont hg) hpeak hr0)
  obtain ⟨f,hf,hm,he⟩ := fin_lower hr hs sol
  have hpr : 0 < lp r f := Real.rpow_pos_of_pos hm _
  exact ⟨f,hf,pos_lp (by norm_num) hr0 (waveCont hf) hpr,
    norm_from_masses (by omega) hr he⟩

/-- The endpoint lower inequality, all p>2, all sparsities. The denominator
is required to be positive. -/
theorem lower_peak {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 0 < s →
    ∃ (a : Fin s → ℂ) (v : Fin s → ℝ),
      let f := Weighted.RealWave a v
      0 < lp p f ∧ EPeak.B p s * lp p f ≤ K * ‖f 0‖ := by
  have hp0 : 0 < p := by linarith
  rcases lt_trichotomy p 4 with h|h|h
  · obtain ⟨K,hK,hw⟩ := sub_ratios hp h h
    refine ⟨K,hK,fun s hs => ?_⟩
    obtain ⟨a,v,hpos,_,he,_⟩ := hw s hs
    exact ⟨a,v,lp_at_zero hp0 (by unfold Weighted.RealWave; fun_prop) hpos,he⟩
  · subst p
    obtain ⟨K,hK,hw⟩ := critical_ratio
    refine ⟨K,hK,fun s hs => ?_⟩
    obtain ⟨a,v,he⟩ := hw s hs
    let f := Weighted.RealWave a v
    change EPeak.B 4 s * lp 4 f < K * ‖f 0‖ at he
    have hpos := lt_of_le_of_lt (mul_nonneg (Bnonneg 4 s (by exact_mod_cast hs)) (lp_nonneg _ _)) he
    refine ⟨a,v,lp_at_zero hp0 ?_ (pos_of_mul_pos_right hpos hK.le),he.le⟩
    unfold Weighted.RealWave
    fun_prop
  · obtain ⟨K,hK,hw⟩ := EPeak.supercritical h
    refine ⟨K,hK,fun s hs => ?_⟩
    obtain ⟨f,hf,hpos,he,_⟩ := hw s hs
    obtain ⟨a,v,rfl⟩ := real_wave hf
    exact ⟨a,v,lp_at_zero hp0 (waveCont hf) hpos,he⟩

/-- All pairs of finite exponents, all s≥4, with a strictly positive
denominator and real frequencies. -/
theorem lower_finite {p r : ℝ} (hp : 2 < p) (hr : p < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 4 ≤ s →
    ∃ (a : Fin s → ℂ) (v : Fin s → ℝ),
      let f := Weighted.RealWave a v
      0 < lp p f ∧ EPeak.B p s ^ (1-p/r) * lp p f ≤ K * lp r f := by
  have hp0 : 0 < p := by linarith
  rcases lt_trichotomy p 4 with h|h|h
  · obtain ⟨K,hK,hw⟩ := sub_ratios hp h hr
    refine ⟨K,hK,fun s hs => ?_⟩
    obtain ⟨a,v,hpos,_,_,he⟩ := hw s (by omega)
    exact ⟨a,v,lp_at_zero hp0 (by unfold Weighted.RealWave; fun_prop) hpos,he⟩
  · subst p
    refine ⟨finConst r ^ (1/(4*r)),Real.rpow_pos_of_pos (finConst_pos _) _,fun s hs => ?_⟩
    obtain ⟨f,hf,hpos,he⟩ := critical_finite hr hs
    obtain ⟨a,v,rfl⟩ := real_wave hf
    exact ⟨a,v,hpos,he⟩
  · obtain ⟨K,hK,hw⟩ := EPeak.supercritical h
    refine ⟨K * 6^(1/r),by positivity,fun s hs => ?_⟩
    obtain ⟨f,hf,hpos,_,he⟩ := hw s (by omega)
    obtain ⟨a,v,rfl⟩ := real_wave hf
    exact ⟨a,v,lp_at_zero hp0 (waveCont hf) hpos,he r hr⟩

/-- All finite pairs and every positive sparsity. For s ≤ 3 use the
constant function, increasing K only by an amount depending on p,r. -/
theorem lower_pairs {p r : ℝ} (hp : 2 < p) (hr : p < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 0 < s →
    ∃ (a : Fin s → ℂ) (v : Fin s → ℝ),
      let f := Weighted.RealWave a v
      0 < lp p f ∧ EPeak.B p s ^ (1-p/r) * lp p f ≤ K * lp r f := by
  obtain ⟨K,hK,hw⟩ := lower_finite hp hr
  let w : ℕ → ℝ := fun s => EPeak.B p s ^ (1-p/r)
  let L := max K (max (w 1) (max (w 2) (w 3)))
  have hKL : K ≤ L := le_max_left _ _
  refine ⟨L, hK.trans_le hKL, fun s hs => ?_⟩
  by_cases h : 4 ≤ s
  · obtain ⟨a,v,hpos,he⟩ := hw s h
    exact ⟨a,v,hpos,he.trans (mul_le_mul_of_nonneg_right hKL (lp_nonneg _ _))⟩
  have hL : w s ≤ L := by
    refine le_trans ?_ (le_max_right _ _)
    interval_cases s
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  let a : Fin s → ℂ := fun k => if k = ⟨0,hs⟩ then 1 else 0
  let v : Fin s → ℝ := fun _ => 0
  have he : Weighted.RealWave a v = (fun _ => 1) := by
    funext t
    simp [Weighted.RealWave,a,v]
  refine ⟨a,v,?_⟩
  rw [he]
  simpa [EPeak.lp,w] using hL

#print axioms critical_finite
#print axioms lower_peak
#print axioms lower_finite
#print axioms lower_pairs
end EMulti
