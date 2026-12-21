import EMultiBase
noncomputable section
namespace Packet
inductive Sum : ℕ → (ℝ → ℂ) → Prop where
  | nil (n : ℕ) : Sum n (fun _ => 0)
  | add {n m : ℕ} {f : ℝ → ℂ} (h : Sum n f) (P : Polynomial ℝ)
    (hp : P.natDegree < m) (u : ℝ) :
    Sum (n+m) (fun t => f t + (↑(P.eval t) : ℂ) * Complex.exp (Complex.I * (u:ℂ) * (t:ℂ)))
end Packet
end
