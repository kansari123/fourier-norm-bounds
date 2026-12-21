import ErdelyiUpper
import EMultiUnified
import Ordered

/-! Final theorem statements. Frequencies in the extremal problem are
strictly increasing, and the input norm must be positive. The constants
are uniform in the number of terms, all frequencies and all amplitudes. -/
open Set EPeak Weighted
noncomputable section
namespace Erdelyi

def peak (f : ℝ → ℂ) : ℝ :=
  sSup ((fun x => ‖f x‖) '' Icc (0:ℝ) 1)

def ratios (s : ℕ) (p : ℝ) (out : (ℝ → ℂ) → ℝ) : Set ℝ :=
  {y | ∃ (a : Fin s → ℂ) (v : Fin s → ℝ), StrictMono v ∧
    0 < lp p (RealWave a v) ∧ y = out (RealWave a v) / lp p (RealWave a v)}

def best (s : ℕ) (p : ℝ) (out : (ℝ → ℂ) → ℝ) : ℝ := sSup (ratios s p out)

def sharp (p : ℝ) (out : (ℝ → ℂ) → ℝ) (scale : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℕ, 0<s →
    (ratios s p out).Nonempty ∧ BddAbove (ratios s p out) ∧
    c * scale s ≤ best s p out ∧ best s p out ≤ C * scale s

lemma assemble {p : ℝ} {out : (ℝ → ℂ) → ℝ} {scale : ℕ → ℝ}
    (hU : ∃ C : ℝ, 0<C ∧ ∀ s : ℕ, 0<s → ∀ (a : Fin s → ℂ) (v : Fin s → ℝ),
      out (RealWave a v) ≤ C * scale s * lp p (RealWave a v))
    (hL : ∃ K : ℝ, 0<K ∧ ∀ s : ℕ, 0<s → ∃ (a : Fin s → ℂ) (v : Fin s → ℝ),
      let f := RealWave a v
      0 < lp p f ∧ scale s * lp p f ≤ K * out f) : sharp p out scale := by
  obtain ⟨C,hC,hu⟩ := hU
  obtain ⟨K,hK,hl⟩ := hL
  refine ⟨K⁻¹,C,inv_pos.mpr hK,hC,fun s hs => ?_⟩
  have up : ∀ y ∈ ratios s p out, y ≤ C * scale s := by
    rintro _ ⟨a,v,_,hp,rfl⟩
    exact (div_le_iff₀ hp).mpr (hu s hs a v)
  have bdd : BddAbove (ratios s p out) := ⟨_,up⟩
  obtain ⟨a,v,hpos,he⟩ := hl s hs
  obtain ⟨b,u,hm,hf⟩ := Weighted.ordered a v
  let f := RealWave a v
  have mem : out f / lp p f ∈ ratios s p out :=
    ⟨b,u,hm,by rw [← hf]; exact hpos,by rw [← hf]⟩
  have ne : (ratios s p out).Nonempty := ⟨_,mem⟩
  refine ⟨ne,bdd,le_trans ?_ (le_csSup bdd mem),csSup_le ne up⟩
  rw [le_div_iff₀ hpos, mul_assoc, inv_mul_le_iff₀ hK]
  exact he

lemma peak_mem {f : ℝ → ℂ} (hc : Continuous f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖f x‖ ≤ peak f :=
  le_csSup (isCompact_Icc.image hc.norm).bddAbove (mem_image_of_mem _ hx)

/-- All pairs of fixed finite exponents in the question. -/
theorem finite {p r : ℝ} (hp : 2 < p) (hr : p < r) :
    sharp p (lp r) (fun s => B p s ^ (1-p/r)) :=
  assemble (Weighted.all_pairs uniform_certificate hp hr) (EMulti.lower_pairs hp hr)

/-- The full closed-interval supremum. -/
theorem uniform {p : ℝ} (hp : 2 < p) :
    sharp p peak (fun s => B p s) := by
  apply assemble
  · obtain ⟨C,hC,hu⟩ := Weighted.all_peaks uniform_certificate hp
    refine ⟨C,hC,fun s hs a v => ?_⟩
    apply csSup_le
    · exact ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact hu s hs a v t ht
  · obtain ⟨K,hK,hl⟩ := EMulti.lower_peak hp
    refine ⟨K,hK,fun s hs => ?_⟩
    obtain ⟨a,v,hpos,h⟩ := hl s hs
    have hc : Continuous (RealWave a v) := by unfold RealWave; fun_prop
    exact ⟨a,v,hpos,h.trans (mul_le_mul_of_nonneg_left
      (peak_mem hc (left_mem_Icc.mpr zero_le_one)) hK.le)⟩

/-- Even a single endpoint realizes the order of the uniform norm. -/
theorem endpoint {p : ℝ} (hp : 2 < p) :
    sharp p (fun f => ‖f 0‖) (fun s => B p s) := by
  refine assemble ?_ (EMulti.lower_peak hp)
  obtain ⟨C,hC,hu⟩ := Weighted.all_peaks uniform_certificate hp
  exact ⟨C,hC,fun s hs a v => hu s hs a v 0 (left_mem_Icc.mpr zero_le_one)⟩

/-- The complete result. -/
theorem sharp_orders (p : ℝ) (hp : 2 < p) :
    sharp p peak (fun s => B p s) ∧
    sharp p (fun f => ‖f 0‖) (fun s => B p s) ∧
    ∀ r : ℝ, p < r → sharp p (lp r) (fun s => B p s ^ (1-p/r)) :=
  ⟨uniform hp, endpoint hp, fun _ hr => finite hp hr⟩

end Erdelyi
end
#print axioms Erdelyi.sharp_orders
