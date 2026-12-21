import RadiusIntegralBase
import CircBounds
open Real MeasureTheory Set Finset
noncomputable section
namespace Circ

theorem radius_integral {s N m : ℕ} [NeZero m] (hs : 1 ≤ s) (hN : 100*s ≤ N)
    {U c : Fin m → ℝ} (hU : ∀ i, 0 < U i) (hc : ∀ i, c i ∈ Icc (-π) π)
    (hB : (∑ i, √(U i)) ≤ 4096*(s:ℝ)/√(N:ℝ)) (F : ℕ → ℂ)
    (hv : ∀ h ∈ Ioc (1/(N:ℝ)) 1,
      Damp.moment N F 2 h ≤ 300000000*(s:ℝ)/N * Damp.cap (1/N) h +
        2000000 * ∑ i, Damp.angular (U i) h +
        8 * (err (P (exp (-h))) (G U c (1/(N:ℝ))) + err (Φ N) (G U c (1/(N:ℝ)))) / (h*√h)) :
    (∑ j ∈ range (2*N+1), √(j:ℝ) * ‖F j‖^2) ≤ 10000000000000*(s:ℝ)/√(N:ℝ) := by
  have hn : 0 < N := by omega
  exact radius_integral_core hs hN hU hc hB F
    (fun _ hh => P_bound (lt_trans (by positivity) hh.1) hh.2) (Φ_bound hn) hv

#print axioms radius_integral
end Circ
end
