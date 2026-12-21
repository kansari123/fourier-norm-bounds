import BundleCore
import Carrier

/-!
All frequencies can be chosen greedily among N bounded carriers. The
choice guarantees alignment on a short interval for the actual sum, and
simultaneously bounds the fourth power of its centered norm.
-/
noncomputable section
namespace Bundle
open EMulti Polynomial Carrier

theorem carrier_step {N : ℕ} (hN : 0 < N) : Step N (μ N) := by
  intro n m b W g hg hw hw0 P hp hp0
  obtain ⟨hS,hg',hb,hpeak⟩ := hg
  have hc : Continuous (fun t => g t - ↑(b t) * μ N t) :=
    hg'.sub ((Complex.continuous_ofReal.comp hb).mul (μ_cont N))
  obtain ⟨j,hj,hP⟩ := greedy hN hc (polyCont P) hw hw0
  let G := fun t => g t + ↑(P.eval t) * z j t
  refine ⟨G, ⟨?_,?_,hb.add (polyCont P),?_⟩,?_⟩
  · have he : G = fun t => g t + ↑(P.eval t) *
        Complex.exp (Complex.I * (↑((j:ℝ)*Real.pi):ℂ) * (t:ℂ)) := by
      funext t
      unfold G z
      rw [Complex.ofReal_mul ((j:ℝ)*Real.pi)]
      ring_nf
    rw [he]
    exact Packet.Sum.add hS P hp _
  · exact hg'.add ((Complex.continuous_ofReal.comp (polyCont P)).mul (z_cont j))
  · intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) (1/(3*(N:ℝ))) := by
      refine ⟨ht.1,ht.2.trans (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) ?_)⟩
      gcongr
      norm_num
    have hle := mul_le_mul_of_nonneg_left (aligned hj ht') (hp0 t)
    simp only [G, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith only [hpeak t ht, hle]
  · have he (t : ℝ) : G t - ↑(b t + P.eval t) * μ N t =
        g t - ↑(b t) * μ N t + ↑(P.eval t) * (z j t - μ N t) := by
      unfold G; rw [Complex.ofReal_add]; ring
    unfold potential
    simp_rw [he]
    exact hP

theorem critical {s J N : ℕ} (hs : J*(2*2^J) ≤ s) (hN : 4^J ≤ N) :
    ∃ g, Packet.Sum s g ∧ (∀ t ∈ Set.Icc (0:ℝ) (1/(16*(N:ℝ))), (J:ℝ)/4 ≤ ‖g t‖) ∧
      (∫ t in (0:ℝ)..1,
        ‖g t - (↑(∑ j ∈ Finset.range J, (B j).eval t) : ℂ)*μ N t‖^4) ≤
        2304 * (J:ℝ) / ((2:ℝ)^J)^2 :=
  complete (carrier_step ((show 0 < (4:ℕ)^J by positivity).trans_le hN)) hs hN

end Bundle
#print axioms Bundle.critical
