import Erdelyi

/-! External type test, in the source paper's q,p notation. Every object
on the statement side is spelled out independently of project definitions.
The proof of answer uses definitional equality. -/
noncomputable section
namespace ExternalCheck

def sumFn {n : ℕ} (a : Fin n → ℂ) (v : Fin n → ℝ) (t : ℝ) : ℂ :=
  ∑ i, a i * Complex.exp (Complex.I * (v i : ℂ) * (t:ℂ))

def L (q : ℝ) (f : ℝ → ℂ) : ℝ := (∫ x in (0:ℝ)..1, ‖f x‖ ^ q) ^ (1/q)

def size (q : ℝ) (n : ℕ) : ℝ :=
  if q < 4 then (n:ℝ) ^ (2/q)
  else if q = 4 then (n:ℝ) ^ (1/2:ℝ) * (Real.log (2*(n:ℝ))) ^ (1/4:ℝ)
  else (n:ℝ) ^ (1/2:ℝ)

def hasOrder (q : ℝ) (measureOutput : (ℝ → ℂ) → ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, 0<n →
    let S := {r : ℝ | ∃ (a : Fin n → ℂ) (v : Fin n → ℝ),
      StrictMono v ∧ 0 < L q (sumFn a v) ∧
        r = measureOutput (sumFn a v) / L q (sumFn a v)}
    S.Nonempty ∧ BddAbove S ∧ c*g n ≤ sSup S ∧ sSup S ≤ C*g n

theorem answer (q : ℝ) (hq : 2 < q) :
    hasOrder q (fun f => sSup ((fun x => ‖f x‖) '' Set.Icc (0:ℝ) 1)) (size q) ∧
    hasOrder q (fun f => ‖f 0‖) (size q) ∧
    ∀ p : ℝ, q < p → hasOrder q (L p) (fun n => size q n ^ (1-q/p)) :=
  Erdelyi.sharp_orders q hq

theorem critical :
    hasOrder 4 (fun f => ‖f 0‖)
      (fun n => (n:ℝ) ^ (1/2:ℝ) * (Real.log (2*(n:ℝ))) ^ (1/4:ℝ)) := by
  have h := (answer 4 (by norm_num)).2.1
  convert h using 1
  funext n
  norm_num [size]

#print axioms answer
#print axioms critical
end ExternalCheck
end
