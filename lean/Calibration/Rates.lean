import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sections 2 and 5. Rate algebra, exact inversion and the lower-bound design.
Real sample sizes are used for the algebra. Integer sample sizes enter via ceilings.
No probabilistic estimate is postulated as a definition of the risk. -/
namespace Calibration.Rates
noncomputable section
open Real

def noise (N : ℝ) := (√N)⁻¹
def edge (m : ℕ) (N : ℝ) := noise N ^ (1 / (m : ℝ))
def rate (m : ℕ) (N Δ : ℝ) := noise N / (max Δ (edge m N)) ^ (m - 1)
def work (m : ℕ) (Δ t : ℝ) := ((t * (max Δ t) ^ (m - 1))⁻¹) ^ 2

variable {N Δ t : ℝ} {m : ℕ}

theorem noise_pos (hn : 0 < N) : 0 < noise N := by
  unfold noise
  positivity

theorem edge_pos (m : ℕ) (hn : 0 < N) : 0 < edge m N :=
  Real.rpow_pos_of_pos (noise_pos hn) _

theorem edge_eq (m : ℕ) (hn : 0 < N) : edge m N = N ^ (-(1 / (2 * (m : ℝ)))) := by
  unfold edge noise
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn.le, ← Real.rpow_mul hn.le]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem edge_pow (hm : 0 < m) (hn : 0 < N) : edge m N ^ m = noise N := by
  unfold edge
  rw [← Real.rpow_mul_natCast (noise_pos hn).le, div_mul_cancel₀ _ (by positivity), Real.rpow_one]

theorem edge_prod (hm : 0 < m) (hn : 0 < N) :
    edge m N * edge m N ^ (m-1) = noise N := by
  rw [← pow_succ', Nat.sub_add_cancel hm, edge_pow hm hn]

theorem rate_antitone (m : ℕ) (hn : 0 < N) : Antitone (rate m N) := by
  intro a b h
  have he := edge_pos m hn
  exact div_le_div_of_nonneg_left (noise_pos hn).le (pow_pos (lt_max_of_lt_right he) _)
    (pow_le_pow_left₀ (le_max_of_le_right he.le) (max_le_max h le_rfl) _)

theorem rate_collision (hm : 0 < m) (hn : 0 < N) (h : Δ ≤ edge m N) :
    rate m N Δ = edge m N := by
  unfold rate
  rw [max_eq_right h]
  exact (div_eq_iff (pow_pos (edge_pos m hn) _).ne').mpr (edge_prod hm hn).symm

theorem rate_separated (m : ℕ) (h : edge m N ≤ Δ) :
    rate m N Δ = noise N / Δ ^ (m-1) := by
  simp only [rate, max_eq_left h]

theorem rate_min (hm : 0 < m) (hn : 0 < N) (hd : 0 < Δ) :
    rate m N Δ = min (edge m N) (noise N / Δ ^ (m-1)) := by
  rcases le_total Δ (edge m N) with h | h
  · rw [rate_collision hm hn h, min_eq_left]
    rw [le_div_iff₀ (pow_pos hd _)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h _)
      (edge_pos m hn).le).trans_eq (edge_prod hm hn)
  · rw [rate_separated m h]
    symm
    apply min_eq_right
    rw [div_le_iff₀ (pow_pos hd _), ← edge_prod hm hn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (edge_pos m hn).le h _) (edge_pos m hn).le

private theorem inverse_aux (hm : 0 < m) (hn : 0 < N) (ht : 0 < t) :
    rate m N Δ ≤ t ↔ noise N ≤ t * (max Δ t) ^ (m-1) := by
  have he := edge_pos m hn
  rcases le_total (edge m N) t with h | h
  · have left : rate m N Δ ≤ t := by
      apply le_trans _ h
      rw [rate, div_le_iff₀ (pow_pos (lt_max_of_lt_right he) _), ← edge_prod hm hn]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le (le_max_right _ _) _) he.le
    have right : noise N ≤ t * (max Δ t) ^ (m-1) := by
      rw [← edge_prod hm hn]
      exact mul_le_mul h (pow_le_pow_left₀ he.le (h.trans (le_max_right Δ t)) _) (by positivity) ht.le
    exact iff_of_true left right
  · rcases le_total (edge m N) Δ with hD | hD
    · rw [rate_separated m hD, max_eq_left (h.trans hD), div_le_iff₀ (pow_pos (he.trans_le hD) _)]
    · rw [rate_collision hm hn hD]
      constructor
      · intro ht'
        rw [le_antisymm h ht', max_eq_right hD, edge_prod hm hn]
      · intro h'
        apply le_of_mul_le_mul_right _ (pow_pos he (m-1))
        rw [edge_prod hm hn]
        exact h'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_max_of_le_right ht.le) (max_le hD h) _) ht.le)

theorem rate_le_iff (hm : 0 < m) (hn : 0 < N) (ht : 0 < t) :
    rate m N Δ ≤ t ↔ work m Δ t ≤ N := by
  have hp : 0 < t * max Δ t ^ (m-1) := mul_pos ht (pow_pos (lt_max_of_lt_right ht) _)
  rw [inverse_aux hm hn ht, noise, inv_le_comm₀ (sqrt_pos.2 hn) hp,
      Real.le_sqrt (inv_pos.mpr hp).le hn.le, work]

theorem work_collision (hm : 0 < m) (h : Δ ≤ t) :
    work m Δ t = (t ^ (2*m))⁻¹ := by
  rw [work, max_eq_right h, ← pow_succ', Nat.sub_add_cancel hm, inv_pow, ← pow_mul, Nat.mul_comm]

theorem work_separated (m : ℕ) (h : t ≤ Δ) :
    work m Δ t = (t ^ 2 * Δ ^ (2 * (m-1)))⁻¹ := by
  rw [work, max_eq_left h, inv_pow, mul_pow, ← pow_mul, Nat.mul_comm (m-1)]

/-- Exact integer inversion of the unit-constant envelope, including the zero gap. -/
theorem least_size (hm : 0 < m) (ht : 0 < t) (Δ : ℝ) :
    IsLeast {n : ℕ | 0 < n ∧ rate m n Δ ≤ t} ⌈work m Δ t⌉₊ := by
  have hp : 0 < work m Δ t := by
    have h : 0 < max Δ t := lt_max_of_lt_right ht
    unfold work
    positivity
  have hc := Nat.le_ceil (work m Δ t)
  have hn := hp.trans_le hc
  refine ⟨⟨by exact_mod_cast hn, (rate_le_iff hm hn ht).mpr hc⟩, ?_⟩
  intro n hn'
  exact Nat.ceil_le.mpr ((rate_le_iff hm (by exact_mod_cast hn'.1) ht).mp hn'.2)

/-- If a risk is bounded on both sides on the asymptotic range, bracket its
first successful integer sample size there. The cutoff can be removed when
earlier sizes fail by monotonicity. -/
theorem risk_sample_bracket (hm : 0 < m) (ht : 0 < t) (R : ℕ → ℝ)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hr : ∀ n ≥ n₀, c * rate m n Δ ≤ R n ∧ R n ≤ C * rate m n Δ)
    {k : ℕ} (hk : IsLeast {n | n₀ ≤ n ∧ R n ≤ t} k) :
    ⌈work m Δ (t / c)⌉₊ ≤ k ∧ k ≤ max n₀ ⌈work m Δ (t / C)⌉₊ := by
  obtain ⟨⟨hkn, hkt⟩, hmin⟩ := hk
  constructor
  · apply Nat.ceil_le.mpr
    apply (rate_le_iff hm (by exact_mod_cast hn₀.trans_le hkn) (div_pos ht hc)).mp
    rw [le_div_iff₀ hc, mul_comm]
    exact ((hr k hkn).1).trans hkt
  · let n := max n₀ ⌈work m Δ (t / C)⌉₊
    have hn : n₀ ≤ n := le_max_left _ _
    refine hmin ⟨hn, ((hr n hn).2).trans ?_⟩
    rw [mul_comm, ← le_div_iff₀ hC]
    exact (rate_le_iff hm (by exact_mod_cast hn₀.trans_le hn) (div_pos ht hC)).mpr
      (Nat.ceil_le.mp (le_max_right _ _))

end
end Calibration.Rates
