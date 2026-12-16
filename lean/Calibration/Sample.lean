import Calibration.Rates

/-! Uniform inversion of two-sided minimax rate bounds, including the finite
prefix of sample sizes and the case of colliding factors. -/

noncomputable section
namespace Calibration.Sample
open Calibration.Rates

variable {m n₀ : ℕ} {Δ D t a b : ℝ}

theorem scale_lower (hm : 0 < m) (ha : 0 < a) (ha' : a ≤ 1)
    (hd : 0 ≤ Δ) (ht : 0 < t) :
    a^(2*m) * work m Δ t ≤ work m Δ (t/a) := by
  have h1 : 0 < max Δ t := lt_max_of_lt_right ht
  have h2 : 0 < max Δ (t/a) := lt_max_of_lt_right (div_pos ht ha)
  have h : max Δ (t/a) * a ≤ max Δ t := by
    rw [max_mul_of_nonneg _ _ ha.le, div_mul_cancel₀ _ ha.ne']
    exact max_le_max (mul_le_of_le_one_right hd ha') le_rfl
  have h' : a^m * (t/a * max Δ (t/a)^(m-1)) ≤ t * max Δ t^(m-1) := by
    calc
      _ = t * (max Δ (t/a) * a)^(m-1) := by
        conv => lhs; arg 1; rw [← Nat.sub_add_cancel hm, pow_succ]
        rw [mul_pow]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) ht.le
  rw [Nat.mul_comm 2 m, pow_mul, work, work, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact h'

theorem scale_upper (hm : 0 < m) (hb : 1 ≤ b) (hd : 0 ≤ Δ) (ht : 0 < t) :
    work m Δ (t/b) ≤ b^(2*m) * work m Δ t := by
  have hb' := zero_lt_one.trans_le hb
  have h1 : 0 < max Δ t := lt_max_of_lt_right ht
  have h2 : 0 < max Δ (t/b) := lt_max_of_lt_right (div_pos ht hb')
  have h : max Δ t ≤ max Δ (t/b) * b := by
    rw [max_mul_of_nonneg _ _ hb'.le, div_mul_cancel₀ _ hb'.ne']
    exact max_le_max (le_mul_of_one_le_right hd hb) le_rfl
  have h' : t * max Δ t^(m-1) ≤ b^m * (t/b * max Δ (t/b)^(m-1)) := by
    calc
      _ ≤ t * (max Δ (t/b) * b)^(m-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le h _) ht.le
      _ = _ := by
        conv => rhs; arg 1; rw [← Nat.sub_add_cancel hm, pow_succ]
        rw [mul_pow]
        field_simp
        ring
  rw [Nat.mul_comm 2 m, pow_mul, work, work, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)]
  exact h'

/-- Uniform constants, an actual least successful integer and both
asymptotic inequalities for every nonnegative separation in the interval. -/
theorem complexity (R : ℝ → ℕ → ℝ) (hm : 0 < m) (hn₀ : 0 < n₀) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hmono : ∀ δ ∈ Set.Icc 0 D, Antitone (R δ))
    (hr : ∀ δ ∈ Set.Icc 0 D, ∀ n ≥ n₀,
      a * rate m n δ ≤ R δ n ∧ R δ n ≤ b * rate m n δ) :
    ∃ t₀ c C : ℝ, 0 < t₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ δ ∈ Set.Icc 0 D, ∀ τ ∈ Set.Ioc 0 t₀, ∃ k : ℕ,
        IsLeast {n : ℕ | 0 < n ∧ R δ n ≤ τ} k ∧
        c * work m δ τ ≤ k ∧ (k : ℝ) ≤ C * work m δ τ := by
  let l := min a 1
  let U := max b 1
  let L := max D 1
  let q := min 1 (min (a * rate m n₀ D / 2) (L^(m-1))⁻¹)
  have hl : 0 < l := lt_min ha one_pos
  have hU : 0 < U := lt_max_of_lt_left hb
  have hL : 0 < L := lt_max_of_lt_left hD
  have hn : 0 < (n₀ : ℝ) := by exact_mod_cast hn₀
  have he := edge_pos m hn
  have hx : 0 < rate m n₀ D := div_pos (noise_pos hn) (pow_pos (lt_max_of_lt_right he) _)
  refine ⟨q, l^(2*m), U^(2*m) + n₀ + 1, ?_, by positivity, by positivity, ?_⟩
  · unfold q; positivity
  intro δ hd τ ht
  have ht' := ht.1
  have h0 : τ < R δ n₀ := by
    have hq : q ≤ a * rate m n₀ D / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact (ht.2.trans hq).trans_lt ((half_lt_self (mul_pos ha hx)).trans_le
      ((mul_le_mul_of_nonneg_left (rate_antitone m hn hd.2) ha.le).trans (hr δ hd n₀ le_rfl).1))
  have hw : 1 ≤ work m δ τ := by
    have hq : q ≤ (L^(m-1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have hz : max δ τ ≤ L :=
      max_le (hd.2.trans (le_max_left _ _)) ((ht.2.trans (min_le_left _ _)).trans (le_max_right _ _))
    have hz' : 0 < max δ τ := lt_max_of_lt_right ht'
    have hw' : τ * (max δ τ)^(m-1) ≤ 1 := by
      exact (mul_le_mul (ht.2.trans hq) (pow_le_pow_left₀ hz'.le hz _)
        (by positivity) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
    exact one_le_pow₀ ((one_le_inv₀ (by positivity)).mpr hw')
  have hr' (n : ℕ) (hn' : n₀ ≤ n) : l * rate m n δ ≤ R δ n ∧ R δ n ≤ U * rate m n δ := by
    have hz : 0 < (n : ℝ) := by exact_mod_cast hn₀.trans_le hn'
    have hp : 0 < rate m n δ := div_pos (noise_pos hz) (pow_pos (lt_max_of_lt_right (edge_pos m hz)) _)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left a 1) hp.le).trans (hr δ hd n hn').1,
      (hr δ hd n hn').2.trans (mul_le_mul_of_nonneg_right (le_max_left b 1) hp.le)⟩
  let S := {n : ℕ | 0 < n ∧ R δ n ≤ τ}
  have hS : S.Nonempty := by
    let n := max n₀ ⌈work m δ (τ/U)⌉₊
    have hN : n₀ ≤ n := le_max_left _ _
    refine ⟨n, hn₀.trans_le hN, (hr' n hN).2.trans ?_⟩
    rw [mul_comm, ← le_div_iff₀ hU]
    exact (rate_le_iff hm (by exact_mod_cast hn₀.trans_le hN) (div_pos ht' hU)).mpr
      (Nat.ceil_le.mp (le_max_right _ _))
  classical
  let k := Nat.find hS
  have hk : IsLeast S k := ⟨Nat.find_spec hS, fun _ h => Nat.find_min' hS h⟩
  have hk' : n₀ ≤ k := le_of_not_gt fun h => not_le.mpr h0 ((hmono δ hd h.le).trans hk.1.2)
  have hv := risk_sample_bracket hm ht' (R δ) hn₀ hl hU hr'
    (show IsLeast {n | n₀ ≤ n ∧ R δ n ≤ τ} k from
      ⟨⟨hk',hk.1.2⟩, fun _ hn' => hk.2 ⟨hn₀.trans_le hn'.1,hn'.2⟩⟩)
  refine ⟨k, hk, (scale_lower hm hl (min_le_right _ _) hd.1 ht').trans (Nat.ceil_le.mp hv.1), ?_⟩
  have hk'' : (k:ℝ) ≤ max (n₀:ℝ) (⌈work m δ (τ / U)⌉₊ : ℝ) := by exact_mod_cast hv.2
  apply hk''.trans
  have hw' := scale_upper hm (le_max_right b 1) hd.1 ht'
  have hc := Nat.ceil_lt_add_one (show 0 ≤ work m δ (τ / U) from sq_nonneg _)
  have hnw := le_mul_of_one_le_right hn.le hw
  have hnn := mul_nonneg (pow_nonneg hU.le (2*m)) (zero_le_one.trans hw)
  change work m δ (τ/U) ≤ U^(2*m) * work m δ τ at hw'
  exact max_le (by linarith) (by linarith)

end Calibration.Sample
