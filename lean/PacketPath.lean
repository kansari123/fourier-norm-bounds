import Packet
import EMultiSub

open EMulti Filter Topology
namespace Packet
noncomputable section
theorem joins {n m : ℕ} {f g : ℝ → ℂ} (hf : Wave n f) (hg : Wave m g) (u : ℝ) :
    Wave (n+m) (fun t => f t + g t * Complex.exp (Complex.I * (u:ℂ) * (t:ℂ))) := by
  obtain ⟨a,w,hw,hf⟩ := hf
  obtain ⟨b,v,hv,hg⟩ := hg
  refine ⟨Fin.append a b, Fin.append w (fun j => v j + Complex.I * (u:ℂ)), ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hw j
    | right j => simp [Fin.append_right, hv]
  · intro t
    simp only [hf, hg, Finset.sum_mul, Fin.sum_univ_add (a:=n) (b:=m),
      Fin.append_left, Fin.append_right, add_mul, Complex.exp_add, mul_assoc]

theorem path {n : ℕ} {f : ℝ → ℂ} (hf : Sum n f) :
    ∃ G : ℝ → ℝ → ℂ, Continuous (Function.uncurry G) ∧ G 0 = f ∧
       ∀ ε, ε ≠ 0 → Wave n (G ε) := by
  induction hf with
  | nil n => exact ⟨fun _ _ => 0, continuous_const, rfl, fun _ _ =>
      ⟨fun _ => 0,fun _ => 0,by simp,by simp⟩⟩
  | add h P hp u ih =>
    obtain ⟨G,hg,h0,hw⟩ := ih
    obtain ⟨D,hd,d0,dw⟩ := polyPath P hp
    refine ⟨fun ε t => G ε t + D ε t * Complex.exp (Complex.I * (u:ℂ) * (t:ℂ)),
      ?_, ?_, fun ε he => joins (hw ε he) (dw ε he) u⟩
    · exact hg.add (hd.mul (show Continuous (fun x : ℝ × ℝ =>
          Complex.exp (Complex.I * (u:ℂ) * (x.2:ℂ))) by fun_prop))
    · simp only [h0, d0]

lemma cont {n : ℕ} {f : ℝ → ℂ} (hf : Sum n f) : Continuous f := by
  obtain ⟨G,hg,rfl,_⟩ := path hf
  exact hg.comp (continuous_const.prodMk continuous_id)

theorem approx {n : ℕ} {f : ℝ → ℂ} (hf : Sum n f) {L U r : ℝ}
    (hr : 0 < r) (hu : mass 4 f < U) (hl : L < mass r f) :
    ∃ g, Wave n g ∧ mass 4 g ≤ U ∧ L ≤ mass r g := by
  obtain ⟨G,hg,rfl,hw⟩ := path hf
  have ha := massCont hg (by norm_num : (0:ℝ)<4)
  have hb := massCont hg hr
  have hh : ∀ᶠ ε in 𝓝[≠] (0:ℝ), mass 4 (G ε) < U ∧ L < mass r (G ε) ∧ ε ≠ 0 := by
    filter_upwards [((ha.tendsto 0).eventually (gt_mem_nhds hu)).filter_mono nhdsWithin_le_nhds,
      ((hb.tendsto 0).eventually (lt_mem_nhds hl)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with ε h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨ε,h₁,h₂,h₃⟩ := hh.exists
  exact ⟨G ε, hw ε h₃, h₁.le, h₂.le⟩

theorem aligned {J N : ℕ} (hJ : 0<J) (hN : 0<N) {g : ℝ → ℂ} (hg : Continuous g)
    (ha : ∀ t ∈ Set.Icc (0:ℝ) (1/(16*(N:ℝ))), (J:ℝ)/4 ≤ ‖g t‖) {r : ℝ} (hr : 0 < r) :
    ((J:ℝ)/4)^r/(32*N) < mass r g := by
  let a : ℝ := 1/(16*(N:ℝ))
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ha0 : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have ht : Continuous (fun t => ‖g t‖^r) := hg.norm.rpow_const fun _ => Or.inr hr.le
  have hi : (∫ _t in (0:ℝ)..a, ((J:ℝ)/4)^r) ≤ ∫ t in (0:ℝ)..a, ‖g t‖^r := by
    apply intervalIntegral.integral_mono_on ha0.le intervalIntegrable_const (ht.intervalIntegrable ..)
    exact fun t h => Real.rpow_le_rpow (by positivity) (ha t h) hr.le
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi
  have hw : (∫ t in (0:ℝ)..a, ‖g t‖^r) ≤ mass r g :=
    intervalIntegral.integral_mono_interval le_rfl ha0.le ha1
      (Filter.Eventually.of_forall (fun t => Real.rpow_nonneg (norm_nonneg (g t)) r)) (ht.intervalIntegrable ..)
  apply lt_of_lt_of_le _ (hi.trans hw)
  unfold a
  rw [div_mul_eq_mul_div,one_mul]
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (by linarith)

end
end Packet
