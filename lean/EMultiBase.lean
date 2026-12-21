import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Polynomial.Basic

noncomputable section
namespace EMulti

def Wave (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ a w : Fin n → ℂ, (∀ j, (w j).re = 0) ∧
   ∀ t : ℝ, f t = ∑ j, a j * Complex.exp (w j * t)

def Pot (x w : ℝ) : ℝ := x^2 + 6*x*w + 3*w^2

def Claim (C : ℝ) (n : ℕ) (W : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ f, Wave n f → ‖f 0 + (p:ℂ)‖^4 ≤ C * ∫ t in (0:ℝ)..1, Pot (‖f t‖^2) (W t)

def Rot (u t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * (-(t*u))) * Complex.I)

end EMulti
end
