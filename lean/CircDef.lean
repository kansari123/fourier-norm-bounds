import FourierImports
open Real MeasureTheory Set
noncomputable section
namespace Circ
def e (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * Complex.I)
def μ : Measure ℝ := (ENNReal.ofReal (1/(2*π))) • volume.restrict (Ioc (-π) π)
def P (r t : ℝ) : ℝ := (1-r^2)/‖1-(r:ℂ)*e t‖^2
end Circ
end
