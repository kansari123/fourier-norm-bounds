import Packet
import EMultiSub

/-!
Aggregation of all frequency clusters for the fourth moment. We separate
the local choice of a carrier from the induction over copies and scales.
-/
noncomputable section
namespace Bundle
open EMulti Polynomial

def Good (N n : ℕ) (b : ℝ → ℝ) (g : ℝ → ℂ) : Prop :=
  Packet.Sum n g ∧ Continuous g ∧ Continuous b ∧
  ∀ t ∈ Set.Icc (0:ℝ) (1/(16*(N:ℝ))), b t / 2 ≤ (g t).re

def potential (u : ℝ → ℂ) (g : ℝ → ℂ) (b W : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, Pot (‖g t - ↑(b t) * u t‖^2) (W t)

def Step (N : ℕ) (u : ℝ → ℂ) : Prop :=
  ∀ {n m : ℕ} {b W : ℝ → ℝ} {g : ℝ → ℂ}, Good N n b g →
  Continuous W → (∀ t, 0 ≤ W t) →
  ∀ P : ℝ[X], P.natDegree < m → (∀ t, 0 ≤ P.eval t) →
   ∃ G, Good N (n+m) (fun t => b t + P.eval t) G ∧
     potential u G (fun t => b t + P.eval t) W ≤
     potential u g b (fun t => W t + 8*(P.eval t)^2)

theorem copies {N n m : ℕ} {u : ℝ → ℂ} (step : Step N u)
    {b W : ℝ → ℝ} {g : ℝ → ℂ}
    (hg : Good N n b g) (hw : Continuous W) (hw0 : ∀ t, 0 ≤ W t)
    (P : ℝ[X]) (hp : P.natDegree < m) (hp0 : ∀ t, 0 ≤ P.eval t) (k : ℕ) :
    ∃ G, Good N (n + k*m) (fun t => b t + k * P.eval t) G ∧
      potential u G (fun t => b t + k * P.eval t) W ≤
      potential u g b (fun t => W t + k * (8 * (P.eval t)^2)) := by
  induction k generalizing W with
  | zero =>
    refine ⟨g, ?_, ?_⟩
    · simpa using hg
    · simp
  | succ k ih =>
    let W' := fun t => W t + 8 * (P.eval t)^2
    have hW' : Continuous W' := hw.add (continuous_const.mul ((polyCont P).pow 2))
    have hW0 (t) : 0 ≤ W' t := add_nonneg (hw0 t) (by positivity)
    obtain ⟨F,hF,hpF⟩ := ih hW' hW0
    obtain ⟨G,hG,hle⟩ := step hF hw hw0 P hp hp0
    have hcost := hle.trans hpF
    have he (t : ℝ) : b t + (↑(k+1) : ℝ) * P.eval t =
        b t + k * P.eval t + P.eval t := by push_cast; ring
    have he' (t : ℝ) : W t + (↑(k+1) : ℝ) * (8 * (P.eval t)^2) =
        W' t + k * (8 * (P.eval t)^2) := by unfold W'; push_cast; ring
    refine ⟨G, ?_, ?_⟩
    · simp_rw [Nat.succ_mul, ← Nat.add_assoc, he]
      exact hG
    · simp_rw [he, he']
      exact hcost

def env (j : ℕ) (t : ℝ) := ∑ i ∈ Finset.range j, (B i).eval t

theorem scales {N n J j : ℕ} {u : ℝ → ℂ} (step : Step N u)
    (hj : j ≤ J) {W : ℝ → ℝ} (hw : Continuous W) (hw0 : ∀ t, 0 ≤ W t) :
    ∃ G, Good N (n + j * (2 * 2^J)) (env j) G ∧
      potential u G (env j) W ≤
      potential u (fun _ => 0) (fun _ => 0) (fun t => W t + 8 * V j t / (2:ℝ)^J) := by
  induction j generalizing W with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp only [Nat.zero_mul, Nat.add_zero]
      exact ⟨Packet.Sum.nil _, continuous_const, by simpa [env] using
        (continuous_const : Continuous (fun _ : ℝ => (0:ℝ))), by simp [env]⟩
    · simp [show env 0 = (fun _ => 0) by funext t; simp [env], V]
  | succ j ih =>
    let k := (2:ℕ)^(J-j)
    have hk : 0 < k := by unfold k; positivity
    have hkj : k * 2^j = 2^J := by unfold k; rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hkr : (k:ℝ) * 2^j = 2^J := by exact_mod_cast hkj
    let P := C (k:ℝ)⁻¹ * B j
    have hp : P.natDegree < 2*2^j := (natDegree_C_mul_le _ _).trans_lt (Bdeg j)
    have hp0 (t) : 0 ≤ P.eval t := by
      rw [show P = C _ * B j from rfl, eval_mul, eval_C]
      exact mul_nonneg (by positivity) (Bpos _ _)
    let W' := fun t => W t + k * (8 * (P.eval t)^2)
    have hW' : Continuous W' := hw.add (continuous_const.mul
      (continuous_const.mul ((polyCont P).pow 2)))
    have hW0 (t) : 0 ≤ W' t := add_nonneg (hw0 t) (by positivity)
    obtain ⟨F,hF,hpF⟩ := ih (by omega) hW' hW0
    obtain ⟨G,hG,hle⟩ := copies step hF hw hw0 P hp hp0 k
    have hcost := hle.trans hpF
    have he (t : ℝ) : env (j+1) t = env j t + k * P.eval t := by
      unfold env P
      rw [Finset.sum_range_succ,eval_mul,eval_C]
      field_simp
    have he' (t : ℝ) : W t + 8 * V (j+1) t / (2:ℝ)^J =
        W' t + 8 * V j t / (2:ℝ)^J := by
      unfold W' P
      rw [V, eval_mul, eval_C, ← hkr]
      field_simp
      ring
    have hb : env (j+1) = fun t => env j t + k * P.eval t := funext he
    have hm : n + (j+1) * (2 * 2^J) = n + j * (2 * 2^J) + k * (2 * 2^j) := by
      rw [← hkj]; ring
    refine ⟨G, ?_, ?_⟩
    · rw [hm,hb]
      exact hG
    · rw [hb]
      simp_rw [he']
      exact hcost

theorem alignment {N J : ℕ} (hN : 4^J ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/(16*(N:ℝ)))) :
    (J:ℝ)/2 ≤ env J t := by
  have hnn : 1 ≤ N := (show 1 ≤ (4:ℕ)^J by exact Nat.one_le_iff_ne_zero.mpr (by positivity)).trans hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hnn
  have ht1 : t * (16*(N:ℝ)) ≤ 1 :=
    (le_div_iff₀ (by linarith : 0 < 16*(N:ℝ))).mp ht.2
  have ht0 : 0 ≤ t := ht.1
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht0, by nlinarith⟩
  calc
    _ = ∑ _i ∈ Finset.range J, (1:ℝ)/2 := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < J := Finset.mem_range.mp hi
      have hq : (2^i : ℝ)^2 ≤ N := by
        have h4 : (4:ℕ)^i ≤ N := le_trans (Nat.pow_le_pow_right (by decide) hi'.le) hN
        have he : ((2:ℕ)^i)^2 = 4^i := by rw [pow_right_comm]; rfl
        exact_mod_cast he.trans_le h4
      linarith only [Bnear i ht', mul_le_mul_of_nonneg_right hq ht0, ht1]

theorem complete {s J N : ℕ} {u : ℝ → ℂ} (step : Step N u)
    (hs : J*(2*2^J) ≤ s) (hN : 4^J ≤ N) :
    ∃ g, Packet.Sum s g ∧ (∀ t ∈ Set.Icc (0:ℝ) (1/(16*(N:ℝ))), (J:ℝ)/4 ≤ ‖g t‖) ∧
      (∫ t in (0:ℝ)..1, ‖g t - (↑(∑ j ∈ Finset.range J, (B j).eval t) : ℂ)*u t‖^4) ≤
        2304 * (J:ℝ) / ((2:ℝ)^J)^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨g,hg,hpot⟩ := scales (n:=n) step (le_refl J)
    (continuous_const (y:=(0:ℝ))) (fun _ => le_rfl)
  refine ⟨g, by rw [Nat.add_comm]; exact hg.1, ?_, ?_⟩
  · intro t ht
    refine le_trans ?_ (Complex.re_le_norm (g t))
    linarith only [alignment hN ht, hg.2.2.2 t ht]
  · have hl : potential u g (env J) (fun _ => 0) =
        (∫ t in (0:ℝ)..1, ‖g t - (↑(∑ j ∈ Finset.range J, (B j).eval t) : ℂ)*u t‖^4) := by
      unfold potential env
      apply intervalIntegral.integral_congr
      intro t _
      unfold Pot
      ring
    have hr : potential u (fun _ => 0) (fun _ => 0)
        (fun t => 0 + 8 * V J t / (2:ℝ)^J) =
        (192 / ((2:ℝ)^J)^2) * ∫ t in (0:ℝ)..1, (V J t)^2 := by
      rw [← intervalIntegral.integral_const_mul]
      unfold potential
      apply intervalIntegral.integral_congr
      intro t _
      simp only [Pot, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero, div_pow]
      ring
    rw [hl,hr] at hpot
    exact hpot.trans ((mul_le_mul_of_nonneg_left (energy J) (by positivity)).trans_eq (by ring))
end Bundle
#print axioms Bundle.complete
