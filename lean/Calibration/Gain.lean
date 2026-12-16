import Calibration.Complexity

/-! Section 7.1. A ratio for the actual least sample sizes.
The hypothesis is the uniform sample complexity proved in Section 5.
It can be instantiated for either loss in Complexity.Both. -/

noncomputable section
namespace Calibration.Gain
open Rates

def factor (m : ℕ) (δ t : ℝ) := max 1 ((δ/t)^(2*(m-1)))

theorem work_ratio {m : ℕ} {δ t : ℝ} (hd : 0 ≤ δ) (ht : 0 < t) :
    work m 0 t / work m δ t = factor m δ t := by
  unfold work factor
  rw [max_eq_right ht.le]
  rcases le_total δ t with h | h
  · have h₁ : δ/t ≤ 1 := (div_le_one ht).mpr h
    rw [max_eq_right h, max_eq_left (pow_le_one₀ (div_nonneg hd ht.le) h₁),
      div_self (by positivity)]
  · have h₁ : 1 ≤ δ/t := (one_le_div ht).mpr h
    have hδ := ht.trans_le h
    rw [max_eq_left h, max_eq_right (one_le_pow₀ h₁), Nat.mul_comm 2 (m-1),
      pow_mul, div_pow, ← div_pow, inv_div_inv, mul_div_mul_left _ _ ht.ne']

/-- Uniform constants apply simultaneously to every threshold and resolution.
The two integer witnesses are least among the positive sample sizes. -/
theorem ratio {m : ℕ} {D : ℝ} {R : ℝ → ℕ → ℝ} (h : Complexity.Uniform m D R) :
    ∃ t₀ a b : ℝ, 0 < t₀ ∧ 0 < a ∧ 0 < b ∧
    ∀ δ ∈ Set.Icc 0 D, ∀ t ∈ Set.Ioc 0 t₀, ∃ u v : ℕ,
      IsLeast {n : ℕ | 0 < n ∧ R 0 n ≤ t} u ∧
      IsLeast {n : ℕ | 0 < n ∧ R δ n ≤ t} v ∧
      a * factor m δ t ≤ (u:ℝ) / v ∧ (u:ℝ) / v ≤ b * factor m δ t := by
  obtain ⟨t₀,c,C,ht₀,hc,hC,hh⟩ := h
  refine ⟨t₀,c/C,C/c,ht₀,div_pos hc hC,div_pos hC hc,?_⟩
  intro δ hd t ht
  obtain ⟨u,hu,hul,huu⟩ := hh 0 ⟨le_rfl,hd.1.trans hd.2⟩ t ht
  obtain ⟨v,hv,hvl,hvu⟩ := hh δ hd t ht
  have hp : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v from hv.1.1)
  have hW : 0 < work m δ t := by
    have hx := ht.1
    have hm : 0 < max δ t := lt_max_of_lt_right hx
    unfold work
    positivity
  refine ⟨u,v,hu,hv,?_⟩
  rw [← work_ratio hd.1 ht.1, div_mul_div_comm, div_mul_div_comm]
  exact ⟨div_le_div₀ (by positivity) hul hp hvu,
    div_le_div₀ ((Nat.cast_nonneg u).trans huu) huu (mul_pos hc hW) hvl⟩

end Calibration.Gain
