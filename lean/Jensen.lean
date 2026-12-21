import JensenBase

/-!
A Jensen bound for nested normalized kernels. The scalar estimate uses
a tangent line at a fixed value a. The only loss from averaging the
second-order remainder comes from splitting a squared difference in two.
-/
open Real MeasureTheory Set
noncomputable section
namespace Circ

private lemma tangent (a y : ℝ) :
    exp (-a) * (1 + a - y) ≤ exp (-y) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-y))
    (Real.exp_pos (-a)).le
  rwa [← Real.exp_add, show -a + (a-y) = -y by ring,
    show a-y+1 = 1+a-y by ring] at h

private lemma lipschitz {a y : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) :
    exp (-a) - exp (-y) ≤ y - a := by
  have h := mul_le_of_le_one_left (sub_nonneg.mpr hay)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  linarith only [tangent a y,h]

private lemma rem_quad {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    exp (-y) ≤ exp (-a) * (1 + a - y) + (y-a)^2 := by
  have h : (exp (-a) - exp (-y)) * (y-a) ≤ (y-a)^2 := by
    rcases le_total a y with hay | hya
    · rw [sq]
      exact mul_le_mul_of_nonneg_right (lipschitz ha hay) (sub_nonneg.mpr hay)
    · have ht := mul_le_mul_of_nonneg_right (lipschitz hy hya) (sub_nonneg.mpr hya)
      linarith only [ht]
  linarith only [h, tangent y a]

private lemma two_stage_scalar {a y t : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (b : ℝ) :
    exp (-y) ≤ exp (-t) * exp (-a) * (1 + a - y) + 2 * exp (-a) * min 1 t +
      8 * ((b-a)^2 + (y-b)^2) := by
  have ht1 : 1 - exp (-t) ≤ min 1 t := le_min
    (sub_le_self _ (exp_pos _).le) (by linarith only [add_one_le_exp (-t)])
  have hn : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hm : (1 - exp (-t)) * exp (-a) ≤ 1 := mul_le_one₀
    (sub_le_self _ (exp_pos _).le) (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  have h1 := mul_le_mul_of_nonneg_right
    (show 1 + a - y ≤ 2 + (y-a)^2 by nlinarith [sq_nonneg (y-a+1/2)])
    (mul_nonneg hn (exp_pos (-a)).le)
  have h2 := mul_le_mul_of_nonneg_right hm (sq_nonneg (y-a))
  have h3 := mul_le_mul_of_nonneg_right ht1 (exp_pos (-a)).le
  have h4 : 2*(y-a)^2 ≤ 8*((b-a)^2+(y-b)^2) := by
    nlinarith only [sq_nonneg (y-2*b+a),sq_nonneg (y-a)]
  linarith only [rem_quad ha hy,h1,h2,h3,h4]

private lemma T_tangent {K G : ℝ → ℝ} (hK : Continuous K)
    (uK : ∀ x, (∫ y, K (x-y) ∂μ) = 1) (hG : Continuous G) (a c x : ℝ) :
    T K (fun y => c * (1 + a - G y)) x = c * (1 + a - T K G x) := by
  rw [T_mul c x, T_sub hK continuous_const hG, T_const uK]

theorem exp_jensen {J G : ℝ → ℝ} (hJ : Continuous J) (nJ : ∀ y, 0 ≤ J y)
    (uJ : ∀ x, (∫ y, J (x-y) ∂μ) = 1) (hG : Continuous G) (x : ℝ) :
    exp (-T J G x) ≤ T J (fun z => exp (-G z)) x := by
  let a := T J G x
  have h := T_mono (f := fun y => exp (-a) * (1 + a - G y))
    (g := fun y => exp (-G y)) hJ nJ (by fun_prop) (by fun_prop)
    (fun y => tangent a (G y)) x
  rw [T_tangent hJ uJ hG, show 1 + a - T J G x = 1 by unfold a; ring, mul_one] at h
  exact h

theorem log_jensen {J G : ℝ → ℝ} (hJ : Continuous J) (nJ : ∀ y, 0 ≤ J y)
    (uJ : ∀ x, (∫ y, J (x-y) ∂μ) = 1) (hG : Continuous G) (x : ℝ) :
    -Real.log (T J (fun z => exp (-G z)) x) ≤ T J G x := by
  have h := log_le_log (exp_pos _) (exp_jensen hJ nJ uJ hG x)
  rw [log_exp] at h
  linarith only [h]

private lemma T_tang_bound {K Y F V W : ℝ → ℝ} (hK : Continuous K) (nK : ∀ y, 0 ≤ K y)
    (uK : ∀ x, (∫ y, K (x-y) ∂μ) = 1) (hY : Continuous Y)
    (hF : Continuous F) (hV : Continuous V) (hW : Continuous W) (a c d x : ℝ)
    (h : ∀ y, F y ≤ c * (1 + a - Y y) + d + 8 * (V y + W y)) :
    T K F x ≤ c * (1 + a - T K Y x) + d + 8 * (T K V x + T K W x) := by
  have hg := T_mono (g := fun y => c * (1 + a - Y y) + d + 8 * (V y + W y))
    hK nK hF (by fun_prop) h x
  rw [T_add hK (by fun_prop) (by fun_prop), T_add hK (by fun_prop) continuous_const,
    T_tangent hK uK hY, T_const uK, T_mul, T_add hK hV hW] at hg
  exact hg

theorem two_kernel {K J G H : ℝ → ℝ} (hK : Continuous K) (nK : ∀ y, 0 ≤ K y)
    (uK : ∀ x, (∫ y, K (x-y) ∂μ) = 1) (hJ : Continuous J) (nJ : ∀ y, 0 ≤ J y)
    (uJ : ∀ x, (∫ y, J (x-y) ∂μ) = 1) (hG : Continuous G) (nG : ∀ y, 0 ≤ G y)
    (nH : ∀ y, 0 ≤ H y) (x : ℝ) :
    T K (T J (fun z => exp (-G z))) x - exp (-T K H x - T K (T J G) x) ≤
      2 * exp (-G x) * min 1 (T K H x) +
      8 * (T K (fun y => (G y - G x)^2) x +
        T K (fun y => T J (fun z => (G z - G y)^2) y) x) := by
  let t := T K H x
  let a := G x
  let c := exp (-t) * exp (-a)
  let d := 2 * exp (-a) * min 1 t
  let F (y : ℝ) := exp (-G y)
  let W (y : ℝ) := T J (fun z => (G z - G y)^2) y
  have hW : Continuous W := T_cont_param (f := fun y z => (G z - G y)^2)
    hJ (by unfold Function.uncurry; fun_prop)
  have hF : Continuous F := by unfold F; fun_prop
  have inner (y : ℝ) :
      T J F y ≤ c * (1 + a - T J G y) + d + 8 * ((G y - a)^2 + W y) := by
    have h := T_tang_bound (V := fun _ => (G y - a)^2) (W := fun z => (G z - G y)^2)
      hJ nJ uJ hG hF continuous_const (by fun_prop) a c d y
      (fun z => two_stage_scalar (nG x) (nG z) (T_nonneg nK nH x) (G y))
    rw [T_const uJ] at h
    exact h
  have outer := T_tang_bound (V := fun y => (G y - a)^2)
    hK nK uK (T_cont hJ hG) (T_cont hJ hF) (by fun_prop) hW a c d x inner
  have ht : c * (1 + a - T K (T J G) x) ≤ exp (-t - T K (T J G) x) := by
    rw [sub_eq_add_neg (-t), Real.exp_add]
    unfold c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tangent _ _) (exp_pos _).le
  exact (sub_le_iff_le_add.mpr (outer.trans
    (by linarith only [ht] : c * (1 + a - T K (T J G) x) + d +
      8 * (T K (fun y => (G y - a)^2) x + T K W x) ≤
      d + 8 * (T K (fun y => (G y - a)^2) x + T K W x) + exp (-t - T K (T J G) x))))

end Circ
end
#print axioms Circ.log_jensen
#print axioms Circ.two_kernel
