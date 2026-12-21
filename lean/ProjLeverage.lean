import FourierImports

/-! Orthogonal projection for an annihilating vector polynomial.
In coefficient space the constraints require a zero remainder modulo
the product of all prescribed linear factors. Repeated nodes therefore
impose multiplicity automatically. -/

namespace Ostro
open Polynomial Finset
open scoped ComplexConjugate InnerProductSpace
noncomputable section

namespace Proj

abbrev Space (N : ℕ) := EuclideanSpace ℂ (Fin N)

/-- Coefficient polynomial, normalized so its evaluation vector has norm one
on the circle for positive N. -/
def poly (N : ℕ) : Space N →ₗ[ℂ] ℂ[X] where
  toFun x := ∑ i : Fin N, C (x i / (Real.sqrt (N : ℝ) : ℂ)) * X ^ i.val
  map_add' x y := by simp [PiLp.add_apply, add_div, add_mul, sum_add_distrib]
  map_smul' a x := by
    simp [PiLp.smul_apply, smul_eq_C_mul, mul_div_assoc, mul_assoc, mul_sum]

theorem deg {N : ℕ} (hN : 0 < N) (x : Space N) : (poly N x).natDegree < N := by
  change (∑ i : Fin N, C (x i / (Real.sqrt (N : ℝ) : ℂ)) * X ^ i.val).natDegree < N
  refine lt_of_le_of_lt ?_ (show N - 1 < N by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_poly {N : ℕ} (x : Space N) (i : Fin N) :
    (poly N x).coeff i = x i / (Real.sqrt (N : ℝ) : ℂ) := by
  change (∑ j : Fin N, C (x j / (Real.sqrt (N : ℝ) : ℂ)) * X ^ j.val).coeff i = _
  rw [finset_sum_coeff]
  simp [coeff_C_mul_X_pow, ← Fin.ext_iff]

theorem mass {N : ℕ} (x : Space N) :
    ∑ k ∈ range N, ‖(poly N x).coeff k‖ ^ 2 = ‖x‖ ^ 2 / (N : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range _ N, PiLp.norm_sq_eq_of_L2 _ x, Finset.sum_div]
  simp_rw [coeff_poly, norm_div, div_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

def row (N : ℕ) (z : ℂ) : Space N :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm (fun i => conj (z ^ i.val))

theorem row_sq (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖row N z‖ ^ 2 = (N : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  change ∑ i : Fin N, ‖conj (z ^ i.val)‖ ^ 2 = (N : ℝ)
  simp [norm_pow, hz]

theorem eval_norm {N : ℕ} (x : Space N) (z : ℂ) :
    ‖(poly N x).eval z‖ ^ 2 = ‖⟪x, row N z⟫_ℂ‖ ^ 2 / (N : ℝ) := by
  have he : (poly N x).eval z = ⟪row N z, x⟫_ℂ / (Real.sqrt (N : ℝ) : ℂ) := by
    change eval z (∑ j : Fin N, C (x j / (Real.sqrt (N : ℝ) : ℂ)) * X ^ j.val) = _
    rw [eval_finset_sum, PiLp.inner_apply, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, eval_pow, eval_X, RCLike.inner_apply]
    change _ = x i * conj (conj (z ^ i.val)) / _
    rw [Complex.conj_conj, div_mul_eq_mul_div]
  rw [he, norm_div, div_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), norm_inner_symm]

/-- Bessel's inequality on the unit circle. -/
theorem total_le {N m : ℕ} (hN : 0 < N) (e : Fin m → Space N)
    (he : Orthonormal ℂ e) (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ i, ‖(poly N (e i)).eval z‖ ^ 2 ≤ 1 := by
  simp_rw [eval_norm]
  rw [← Finset.sum_div, div_le_iff₀ (show (0 : ℝ) < N by positivity), one_mul,
      ← row_sq N hz]
  exact he.sum_inner_products_le _

def remainder {s : ℕ} (N : ℕ) (Q : ℂ[X]) : Space N →ₗ[ℂ] (Fin s → ℂ) :=
  LinearMap.pi (fun i : Fin s => (lcoeff ℂ i.val).comp ((modByMonicHom Q).comp (poly N)))

theorem divides {N s : ℕ} {Q : ℂ[X]} (hQ : Q.Monic) (hd : Q.natDegree ≤ s)
    (x : Space N) (hx : x ∈ LinearMap.ker (remainder (s := s) N Q)) :
    Q ∣ poly N x := by
  apply (modByMonic_eq_zero_iff_dvd hQ).mp
  have hds : Q.degree ≤ (s : WithBot ℕ) := degree_le_natDegree.trans (by exact_mod_cast hd)
  rw [← sum_modByMonic_coeff hQ hds]
  apply sum_eq_zero
  intro i _
  have h : ((poly N x) %ₘ Q).coeff i = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) i
  rw [h, map_zero]

theorem dim {N s : ℕ} (T : Space N →ₗ[ℂ] (Fin s → ℂ)) :
    N ≤ s + Module.finrank ℂ (LinearMap.ker T) := by
  have h := T.finrank_range_add_finrank_ker
  have hle := (LinearMap.range T).finrank_le
  rw [Module.finrank_pi, Fintype.card_fin] at hle
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  omega

end Proj

/-- A contractive vector polynomial with the full product as a common divisor.
Its mean squared norm is at least 1 − s/N in coefficient form. -/
theorem projection_leverage_dvd {N s : ℕ} (hs : s < N) (ξ : Fin s → ℂ) :
    ∃ (m : ℕ) (R : Fin m → ℂ[X]), (∀ i, (R i).natDegree < N) ∧
      (∀ i, (∏ j, (X - C (ξ j))) ∣ R i) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ∑ i, ‖(R i).eval z‖ ^ 2 ≤ 1) ∧
      1 - (s:ℝ) / N ≤ ∑ i, ∑ k ∈ range N, ‖(R i).coeff k‖ ^ 2 := by
  have hN := Nat.zero_lt_of_lt hs
  let Q : ℂ[X] := ∏ j, (X - C (ξ j))
  have hQ : Q.Monic := monic_prod_X_sub_C ξ univ
  have hd : Q.natDegree ≤ s := by
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (ξ j))]
    simp
  let T := Proj.remainder (s := s) N Q
  let V := LinearMap.ker T
  let m := Module.finrank ℂ V
  let b := stdOrthonormalBasis ℂ V
  let e : Fin m → Proj.Space N := V.subtypeₗᵢ ∘ b
  have he : Orthonormal ℂ e := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  refine ⟨m, (fun i => Proj.poly N (e i)), fun i => Proj.deg hN (e i), ?_,
    Proj.total_le hN e he, ?_⟩
  · intro i
    exact Proj.divides hQ hd (e i) (b i).property
  · have hm : (N : ℝ) ≤ (s : ℝ) + (m : ℝ) := by
      exact_mod_cast (show N ≤ s + m from Proj.dim T)
    simp_rw [Proj.mass, he.norm_eq_one, one_pow]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, mul_one,
        sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity), one_mul]
    linarith

/-- Version requiring only pointwise vanishing. -/
theorem projection_leverage {N s : ℕ} (hs : s < N) (ξ : Fin s → ℂ) :
    ∃ (m : ℕ) (R : Fin m → ℂ[X]), (∀ i, (R i).natDegree < N) ∧
      (∀ i j, (R i).eval (ξ j) = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ∑ i, ‖(R i).eval z‖ ^ 2 ≤ 1) ∧
      1 - (s:ℝ) / N ≤ ∑ i, ∑ k ∈ range N, ‖(R i).coeff k‖ ^ 2 := by
  obtain ⟨m, R, hr, hd, he, hm⟩ := projection_leverage_dvd hs ξ
  refine ⟨m, R, hr, ?_, he, hm⟩
  intro i j
  obtain ⟨P,hP⟩ := hd i
  rw [hP, eval_mul, eval_prod]
  exact mul_eq_zero_of_left (prod_eq_zero (mem_univ j) (by simp)) _

end
end Ostro
#print axioms Ostro.projection_leverage_dvd
#print axioms Ostro.projection_leverage
