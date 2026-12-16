import Mathlib.Data.Fin.Tuple.Sort
import Calibration.Upper
import Calibration.Directions
import Calibration.Cumulants
import Calibration.Nodes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# One-sided separation and matched scalar intervals (Section 3)

This file proves the separated branch using a dual test polynomial. Its coefficients
annihilate all but one matched increment. The mean value theorem puts a zero of
the derivative in each of the other matching intervals. A singleton interval
contributes a derivative constraint directly. This replaces sign changes and
Stieltjes integration by finite-dimensional linear algebra and real differentiation.
-/

noncomputable section
namespace Calibration.Matching
open Set
open scoped BigOperators

variable {m : ℕ}

def test (k : Fin m → ℕ) (c : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ r, c r * x ^ k r

def gradTest (k : Fin m → ℕ) (c : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ r, c r * ((k r : ℝ) * x ^ (k r - 1))

theorem test_derivative (k : Fin m → ℕ) (c : Fin m → ℝ) (x : ℝ) :
    HasDerivAt (test k c) (gradTest k c x) x := by
  unfold test gradTest
  exact HasDerivAt.sum fun r _ => (hasDerivAt_pow (k r) x).const_mul (c r)

def secant (k : Fin m → ℕ) (c : Fin m → ℝ) (a b : ℝ) : ℝ :=
  if a = b then gradTest k c a else (test k c a - test k c b) / (a - b)

theorem secant_identity (k : Fin m → ℕ) (c : Fin m → ℝ) (a b : ℝ) :
    secant k c a b * (a - b) = test k c a - test k c b := by
  unfold secant
  split
  · subst b; simp
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr ‹a ≠ b›)

theorem secant_point (k : Fin m → ℕ) (c : Fin m → ℝ) (a b : ℝ) :
    ∃ z ∈ uIcc a b, gradTest k c z = secant k c a b := by
  have hcont : Continuous (test k c) :=
    continuous_iff_continuousAt.mpr fun x => (test_derivative k c x).continuousAt
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope (test k c) (gradTest k c)
      h hcont.continuousOn (fun x _ => test_derivative k c x)
    refine ⟨z, mem_uIcc_of_le hz.1.le hz.2.le, ?_⟩
    rw [hz', secant, if_neg h.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  · exact ⟨a, left_mem_uIcc, by rw [secant, if_pos h]⟩
  · obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope (test k c) (gradTest k c)
      h hcont.continuousOn (fun x _ => test_derivative k c x)
    exact ⟨z, mem_uIcc_of_ge hz.1.le hz.2.le, by rw [hz', secant, if_neg h.ne']⟩

/-- A test with zero secant on the other m-1 intervals. -/
theorem dual_test (k : Fin m → ℕ) (a b : Fin m → ℝ) (i : Fin m) :
    ∃ c : Fin m → ℝ, c ≠ 0 ∧ ∀ j, j ≠ i → secant k c (a j) (b j) = 0 := by
  let L : (Fin m → ℝ) →ₗ[ℝ] ({j : Fin m // j ≠ i} → ℝ) :=
    { toFun := fun c j => secant k c (a j) (b j)
      map_add' := by
        intro c d
        ext j
        simp only [Pi.add_apply, secant, test, gradTest, add_mul, Finset.sum_add_distrib]
        split <;> ring
      map_smul' := by
        intro t c
        ext j
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, secant, test, gradTest,
          mul_assoc, ← Finset.mul_sum]
        split <;> ring }
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi, Module.finrank_pi]
    exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
  obtain ⟨c, hc, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨c, hne, fun j hj =>
    congrFun (LinearMap.mem_ker.mp hc) (⟨j, hj⟩ : {j : Fin m // j ≠ i})⟩

/-- An l-infinity bound on the m power-sum errors is dual to an l-one
coefficient bound on the discrepancy of the test. -/
theorem dual_discrepancy (k : Fin m → ℕ) (a b c : Fin m → ℝ) {ε : ℝ}
    (hmom : ∀ r, |(∑ i, a i ^ k r) - (∑ i, b i ^ k r)| ≤ ε) :
    |∑ i, (test k c (a i) - test k c (b i))| ≤ (∑ r, |c r|) * ε := by
  have heq : ∑ i, (test k c (a i) - test k c (b i)) =
      ∑ r, c r * ((∑ i, a i ^ k r) - (∑ i, b i ^ k r)) := by
    simp only [test, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [heq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hmom r) (abs_nonneg _)

/-- A quantitative generalized Vandermonde inequality on a fixed interval.
The derivative matrix has entries k_r z_j^(k_r-1). This is a statement
about evaluations at points, with no reference to two-list matching. -/
def EvaluationBound (k : Fin m → ℕ) (lo hi V : ℝ) : Prop :=
  ∀ (s : ℝ) (z c : Fin m → ℝ) (i : Fin m), 0 < s →
    (∀ j, z j ∈ Icc lo hi) →
    (∀ r t, r ≠ t → s ≤ |z r - z t|) →
    (∀ j, j ≠ i → gradTest k c (z j) = 0) →
    (∑ r, |c r|) * s ^ (m - 1) ≤ V * |gradTest k c (z i)|

/-- A direct local inverse inequality, valid also for zero-length intervals. -/
theorem disjoint_inverse {k : Fin m → ℕ} {a b : Fin m → ℝ} {s lo hi ε V : ℝ}
    (hs : 0 < s) (hV : 0 ≤ V) (heval : EvaluationBound k lo hi V)
    (ha : ∀ j, a j ∈ Icc lo hi) (hb : ∀ j, b j ∈ Icc lo hi)
    (hgap : ∀ r t, r ≠ t → ∀ x ∈ uIcc (a r) (b r), ∀ y ∈ uIcc (a t) (b t),
      s ≤ |x - y|)
    (hmom : ∀ r, |(∑ i, a i ^ k r) - (∑ i, b i ^ k r)| ≤ ε)
    (i : Fin m) : |a i - b i| * s ^ (m - 1) ≤ V * ε := by
  obtain ⟨c, hne, hzero⟩ := dual_test k a b i
  have hpos : 0 < ∑ r, |c r| := by
    obtain ⟨r, hr⟩ : ∃ r, c r ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    exact Finset.sum_pos' (fun r _ => abs_nonneg _) ⟨r, Finset.mem_univ r, abs_pos.mpr hr⟩
  choose z hz hsec using fun j => secant_point k c (a j) (b j)
  have hbound := heval s z c i hs (fun j => uIcc_subset_Icc (ha j) (hb j) (hz j))
    (fun r t hrt => hgap r t hrt _ (hz r) _ (hz t))
    (fun j hj => (hsec j).trans (hzero j hj))
  have heq : ∑ j, (test k c (a j) - test k c (b j)) =
      gradTest k c (z i) * (a i - b i) := by
    rw [Finset.sum_eq_single i, hsec, secant_identity]
    · intro j _ hj
      rw [← secant_identity, hzero j hj, zero_mul]
    · simp
  have hdual := dual_discrepancy k a b c hmom
  rw [heq, abs_mul] at hdual
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ((∑ r, |c r|) * s ^ (m - 1)) * |a i - b i| := by ring
    _ ≤ V * |gradTest k c (z i)| * |a i - b i| :=
      mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    _ = V * (|gradTest k c (z i)| * |a i - b i|) := by ring
    _ ≤ V * ((∑ r, |c r|) * ε) := mul_le_mul_of_nonneg_left hdual hV
    _ = _ := by ring

section Geometry

variable {X : Type*} [PseudoMetricSpace X]
  {a b : Fin m → ℝ} {A B : Fin m → X} {κ Δ d : ℝ}

/-- Only A needs to be separated. B may have repeated factors. -/
theorem cross_to_intervals
    (hκ : 0 < κ) (hsmall : d < κ * Δ / 8)
    (hsep : ∀ i j, i ≠ j → Δ ≤ dist (A i) (A j))
    (hcross : ∀ i j, κ * dist (A i) (B j) ≤ |a i - b j|)
    (hmatch : ∀ i, |a i - b i| ≤ d)
    (i j : Fin m) (hij : i ≠ j) (x : ℝ) (hx : x ∈ uIcc (a i) (b i))
    (y : ℝ) (hy : y ∈ uIcc (a j) (b j)) :
    κ * Δ / 2 ≤ |x - y| := by
  have htri := mul_le_mul_of_nonneg_left
    ((hsep i j hij).trans (dist_triangle_right (A i) (A j) (B j))) hκ.le
  have hdist : |a i - b j| ≤ |a i - x| + (|x - y| + |y - b j|) := by
    simp only [← Real.dist_eq]
    exact (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
  have hx' : |a i - x| ≤ d := by
    rcases mem_uIcc.mp hx with hx | hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx.1)]
      linarith [(abs_le.mp (hmatch i)).1, hx.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
      linarith [(abs_le.mp (hmatch i)).2, hx.1]
  have hy' : |y - b j| ≤ d := by
    rcases mem_uIcc.mp hy with hy | hy
    · rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
      linarith [(abs_le.mp (hmatch j)).1, hy.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith [(abs_le.mp (hmatch j)).2, hy.2]
  linarith [hcross i j, hcross j j, hmatch j, abs_nonneg (a j - b j)]

/-- The far branch follows from the global inverse alone. -/
theorem far_branch {G ε : ℝ} (hm : 0 < m) (hd : 0 ≤ d)
    (hκ : 0 < κ) (hΔ : 0 < Δ) (hfar : κ * Δ / 8 ≤ d)
    (hglobal : d ^ m ≤ G * ε) :
    d * Δ ^ (m - 1) ≤ ((8 / κ) ^ (m - 1) * G) * ε := by
  have hle : Δ ≤ 8 / κ * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith
  calc
    _ ≤ d * (8 / κ * d) ^ (m - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ.le hle _) hd
    _ = (8 / κ) ^ (m - 1) * (d ^ (m - 1) * d) := by rw [mul_pow]; ring
    _ = (8 / κ) ^ (m - 1) * d ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    _ ≤ (8 / κ) ^ (m - 1) * (G * ε) := mul_le_mul_of_nonneg_left hglobal (by positivity)
    _ = _ := by ring

/-- Inverse matching in the form d ≤ min((G ε)^(1/m), C ε / Δ^(m-1)).
The global power-sum lemma enters as hglobal after sorting. -/
theorem separated_matching {k : Fin m → ℕ} {lo hi ε G V : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hsep : ∀ i j, i ≠ j → Δ ≤ dist (A i) (A j))
    (hcross : ∀ i j, κ * dist (A i) (B j) ≤ |a i - b j|)
    (hmatch : ∀ i, |a i - b i| ≤ d)
    (i : Fin m) (hmax : |a i - b i| = d)
    (ha : ∀ j, a j ∈ Icc lo hi) (hb : ∀ j, b j ∈ Icc lo hi)
    (hmom : ∀ r, |(∑ j, a j ^ k r) - (∑ j, b j ^ k r)| ≤ ε)
    (hglobal : d ^ m ≤ G * ε) (hV : 0 ≤ V) (heval : EvaluationBound k lo hi V) :
    d ≤ min ((G * ε) ^ (m : ℝ)⁻¹)
      (max ((8 / κ) ^ (m - 1) * G) ((2 / κ) ^ (m - 1) * V) * ε / Δ ^ (m - 1)) := by
  have hd := (abs_nonneg _).trans (hmatch i)
  refine le_min ?_ ((le_div_iff₀ (pow_pos hΔ _)).mpr ?_)
  · rw [Real.le_rpow_inv_iff_of_pos hd ((pow_nonneg hd _).trans hglobal)
      (by exact_mod_cast hm : 0 < (m : ℝ)), Real.rpow_natCast]
    exact hglobal
  rcases le_or_gt (κ * Δ / 8) d with hfar | hsmall
  · exact (far_branch hm hd hκ hΔ hfar hglobal).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  · have hs : 0 < κ * Δ / 2 := by positivity
    have hlocal := disjoint_inverse hs hV heval ha hb
      (cross_to_intervals hκ hsmall hsep hcross hmatch) hmom i
    rw [hmax] at hlocal
    calc
      _ = (2 / κ) ^ (m - 1) * (d * (κ * Δ / 2) ^ (m - 1)) := by
        rw [mul_left_comm, ← mul_pow, show 2 / κ * (κ * Δ / 2) = Δ by field_simp; ring]
      _ ≤ (2 / κ) ^ (m - 1) * (V * ε) := mul_le_mul_of_nonneg_left hlocal (by positivity)
      _ = ((2 / κ) ^ (m - 1) * V) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hε

/-- The same ordered matching controls every factor and gives a two-sided
cover of the underlying sets, even when repetitions are discarded. -/
theorem lift_matching {R : ℝ} (hκ : 0 < κ)
    (hcross : ∀ i j, κ * dist (A i) (B j) ≤ |a i - b j|)
    (hmatch : ∀ i, |a i - b i| ≤ d) (hbound : d ≤ R) :
    (∀ i, dist (A i) (B i) ≤ R / κ) ∧
    (∀ x ∈ range A, ∃ y ∈ range B, dist x y ≤ R / κ) ∧
    (∀ y ∈ range B, ∃ x ∈ range A, dist y x ≤ R / κ) := by
  have hp : ∀ i, dist (A i) (B i) ≤ R / κ := by
    intro i
    rw [le_div_iff₀ hκ, mul_comm]
    exact (hcross i i).trans ((hmatch i).trans hbound)
  refine ⟨hp, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨B i, mem_range_self i, hp i⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨A i, mem_range_self i, by rw [dist_comm]; exact hp i⟩

end Geometry

/-! ## A generalized Vandermonde bound by repeated Rolle

To estimate one coefficient of q = gradTest k c, multiply q by the
denominator of the Lagrange basis polynomial at zᵢ. The resulting
polynomial agrees at all m nodes with q(zᵢ) times the Lagrange numerator.
Apply the operators x d/dx - e for every other exponent e. Each operation
loses at most one zero in the positive interval, by Rolle after division
by x^e. At the remaining point a single coefficient survives on the left.
This argument avoids invoking a Schur polynomial identity.
-/

section Euler
open Finset

/-- One step of the weighted Rolle argument. -/
theorem lose_one {lo hi : ℝ} (hlo : 0 < lo) {f g : ℝ → ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Icc lo hi ∧ f x = 0) :
    ∃ W : Finset ℝ, S.card ≤ W.card + 1 ∧ ∀ x ∈ W, x ∈ Icc lo hi ∧ g x = 0 := by
  classical
  have hbetween : ∀ x y : ℝ, ∃ z : ℝ,
      x ∈ S → y ∈ S → x < y → z ∈ Ioo x y ∧ z ∈ Icc lo hi ∧ g z = 0 := by
    intro x y
    by_cases h : x ∈ S ∧ y ∈ S ∧ x < y
    · obtain ⟨hx, hy, hxy⟩ := h
      obtain ⟨hxI, hfx⟩ := hS x hx
      obtain ⟨hyI, hfy⟩ := hS y hy
      have hx0 := hlo.trans_le hxI.1
      have hc : ContinuousOn f (Icc x y) :=
        fun u hu => (hd u (hx0.trans_le hu.1)).continuousAt.continuousWithinAt
      obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_zero hxy hc (hfx.trans hfy.symm)
        (fun u hu => hd u (hx0.trans hu.1))
      exact ⟨z, fun _ _ _ => ⟨hz, ⟨hxI.1.trans hz.1.le, hz.2.le.trans hyI.2⟩, heq⟩⟩
    · exact ⟨0, fun ha hb hlt => (h ⟨ha, hb, hlt⟩).elim⟩
  choose p hp using hbetween
  let W := ((S ×ˢ S).image (fun v : ℝ × ℝ => p v.1 v.2)).filter
    (fun t => t ∈ Icc lo hi ∧ g t = 0)
  refine ⟨W, Finset.card_le_of_interleaved ?_, fun _ hu => (Finset.mem_filter.mp hu).2⟩
  intro x hx y hy hxy _
  have hh := hp x y hx hy hxy
  exact ⟨p x y, Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩, hh.2⟩, hh.1⟩

/-- Applying a set of Euler operators to a monomial multiplies it by this factor. -/
def multip (e : Fin m → ℕ) (T : Finset (Fin m)) (n : ℕ) : ℝ :=
  ∏ r ∈ T, ((n : ℝ) - (e r : ℝ))

variable {ι : Type*}

def weighted (e : Fin m → ℕ) (T : Finset (Fin m)) (S : Finset ι)
    (a : ι → ℝ) (n : ι → ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ S, a j * multip e T (n j) * x ^ n j

theorem mono_deriv (b : ℝ) (n v : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => b * t ^ n / t ^ v)
      (b * ((n : ℝ) - v) * x ^ n / x ^ (v + 1)) x := by
  have hpow : ∀ q : ℕ, x ^ (q - 1) * x * (q : ℝ) = x ^ q * q := by
    intro q
    cases q with
    | zero => simp
    | succ q => simp [pow_succ]
  convert ((hasDerivAt_pow n x).const_mul b).div (hasDerivAt_pow v x)
    (pow_ne_zero v hx.ne') using 1
  rw [pow_succ]
  field_simp
  linear_combination -b * x ^ (v * 2) * hpow n + b * x ^ n * x ^ v * hpow v

theorem weighted_deriv (e : Fin m → ℕ) (T : Finset (Fin m)) (S : Finset ι)
    (a : ι → ℝ) (n : ι → ℕ) (r : Fin m) (hr : r ∉ T) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => weighted e T S a n t / t ^ e r)
      (weighted e (insert r T) S a n x / x ^ (e r + 1)) x := by
  simp only [weighted, div_eq_mul_inv, Finset.sum_mul, multip, Finset.prod_insert hr]
  refine HasDerivAt.sum fun j _ => ?_
  simp only [← div_eq_mul_inv]
  convert mono_deriv (a j * ∏ l ∈ T, ((n j : ℝ) - (e l : ℝ))) (n j) (e r) hx using 1
  ring

/-- Elimination of any prescribed finite collection of exponents. -/
theorem weighted_rolle {lo hi : ℝ} (hlo : 0 < lo) (e : Fin m → ℕ)
    (F : Finset (Fin m) → ℝ → ℝ)
    (hd : ∀ T r, r ∉ T → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => F T t / t ^ e r)
        (F (insert r T) x / x ^ (e r + 1)) x)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Icc lo hi ∧ F ∅ x = 0) (T : Finset (Fin m)) :
    ∃ W : Finset ℝ, S.card ≤ W.card + T.card ∧ ∀ x ∈ W, x ∈ Icc lo hi ∧ F T x = 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨S, by simp, hS⟩
  | @insert r T hr ih =>
    obtain ⟨W, hcard, hW⟩ := ih
    obtain ⟨W', hc', hW'⟩ := lose_one hlo (hd T r hr) W (hi := hi) (by
      intro x hx
      exact ⟨(hW x hx).1, by rw [(hW x hx).2, zero_div]⟩)
    refine ⟨W', by rw [card_insert_of_not_mem hr]; omega, ?_⟩
    intro x hx
    obtain ⟨hxI, heq⟩ := hW' x hx
    refine ⟨hxI, ?_⟩
    exact (div_eq_zero_iff.mp heq).resolve_right
      (pow_ne_zero _ (hlo.trans_le hxI.1).ne')

/-- The same m-1 indices occur in the Lagrange numerator and the Euler product. -/
def exceptIdx (i : Fin m) : Finset (Fin m) := Finset.univ.erase i

@[simp] theorem mem_exceptIdx {i j : Fin m} : j ∈ exceptIdx i ↔ j ≠ i := by
  simp [exceptIdx]

@[simp] theorem card_exceptIdx (i : Fin m) : (exceptIdx i).card = m - 1 := by
  simp [exceptIdx]

def expo (k : Fin m → ℕ) : Fin m → ℕ := fun j => k j - 1

def leftPoly (k : Fin m → ℕ) (c : Fin m → ℝ) (T : Finset (Fin m)) :=
  weighted (expo k) T univ (fun j => c j * (k j : ℝ)) (expo k)

def numerator (e : Fin m → ℕ) (z : Fin m → ℝ) (i : Fin m) (T : Finset (Fin m)) :=
  weighted e T (exceptIdx i).powerset
    (fun S => ∏ j ∈ exceptIdx i \ S, -(z j)) Finset.card

theorem numerator_empty (e : Fin m → ℕ) (z : Fin m → ℝ) (i : Fin m) (x : ℝ) :
    numerator e z i ∅ x = ∏ j ∈ exceptIdx i, (x - z j) := by
  rw [show (∏ j ∈ exceptIdx i, (x - z j)) = (∏ j ∈ exceptIdx i, (x + -(z j))) by simp [sub_eq_add_neg], Finset.prod_add]
  simp only [Finset.prod_const, numerator, weighted,
    multip, Finset.prod_empty, mul_one]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem left_empty (k : Fin m → ℕ) (c : Fin m → ℝ) (x : ℝ) :
    leftPoly k c ∅ x = gradTest k c x := by
  simp [leftPoly, weighted, multip, gradTest, expo, mul_assoc]

theorem left_single (k : Fin m → ℕ) (c : Fin m → ℝ) (r : Fin m) (x : ℝ) :
    leftPoly k c (exceptIdx r) x =
      c r * (k r : ℝ) * multip (expo k) (exceptIdx r) (expo k r) * x ^ expo k r := by
  unfold leftPoly weighted
  refine Finset.sum_eq_single r ?_ (by simp)
  intro j _ hj
  have hz : multip (expo k) (exceptIdx r) (expo k j) = 0 :=
    Finset.prod_eq_zero (mem_exceptIdx.mpr hj) (sub_self _)
  rw [hz, mul_zero, zero_mul]

/-- Eliminate the m-1 unwanted coefficients at a point in the interval. -/
theorem isolate_coefficient {lo hi : ℝ} (hlo : 0 < lo) (k : Fin m → ℕ)
    (z c : Fin m → ℝ) (i r : Fin m) (hz : ∀ j, z j ∈ Icc lo hi)
    (hinj : Function.Injective z)
    (hzero : ∀ j, j ≠ i → gradTest k c (z j) = 0) :
    ∃ x ∈ Icc lo hi,
      (∏ j ∈ exceptIdx i, (z i - z j)) *
        (c r * (k r : ℝ) * multip (expo k) (exceptIdx r) (expo k r) * x ^ expo k r) =
      gradTest k c (z i) * numerator (expo k) z i (exceptIdx r) x := by
  classical
  let P := ∏ j ∈ exceptIdx i, (z i - z j)
  let Q := gradTest k c (z i)
  let F := fun (T : Finset (Fin m)) (x : ℝ) =>
    P * leftPoly k c T x - Q * numerator (expo k) z i T x
  have hd : ∀ T l, l ∉ T → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => F T t / t ^ expo k l)
        (F (insert l T) x / x ^ (expo k l + 1)) x := by
    intro T l hl x hx
    simp only [F, leftPoly, numerator, sub_div, mul_div_assoc]
    exact ((weighted_deriv _ _ _ _ _ _ hl hx).const_mul P).sub
      ((weighted_deriv _ _ _ _ _ _ hl hx).const_mul Q)
  let S := Finset.univ.image z
  have hS : ∀ x ∈ S, x ∈ Icc lo hi ∧ F ∅ x = 0 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨hz j, ?_⟩
    simp only [F, left_empty, numerator_empty]
    by_cases hj : j = i
    · subst j; exact sub_eq_zero.mpr (mul_comm P Q)
    · have hpr : ∏ l ∈ exceptIdx i, (z j - z l) = 0 :=
        Finset.prod_eq_zero (mem_exceptIdx.mpr hj) (sub_self _)
      rw [hzero j hj, hpr, mul_zero, mul_zero, sub_self]
  obtain ⟨W, hcard, hW⟩ := weighted_rolle hlo (expo k) F hd S hS (exceptIdx r)
  have hSc : S.card = m := by
    rw [show S = Finset.univ.image z by rfl, Finset.card_image_of_injective _ hinj]
    simp
  rw [hSc, card_exceptIdx] at hcard
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < W.card by have := i.isLt; omega)
  refine ⟨x, (hW x hx).1, ?_⟩
  rw [← left_single]
  exact sub_eq_zero.mp (hW x hx).2

/-- Explicit bound for the transformed Lagrange numerator. -/
def numeratorBound (e : Fin m → ℕ) (hi : ℝ) (i r : Fin m) : ℝ :=
  ∑ t ∈ (exceptIdx i).powerset,
    hi ^ (exceptIdx i \ t).card * |multip e (exceptIdx r) t.card| * hi ^ t.card

theorem numerator_bound {lo hi : ℝ} (hlo : 0 < lo) (e : Fin m → ℕ) (z : Fin m → ℝ)
    (hz : ∀ j, z j ∈ Icc lo hi) (i r : Fin m) {x : ℝ} (hx : x ∈ Icc lo hi) :
    |numerator e z i (exceptIdx r) x| ≤ numeratorBound e hi i r := by
  unfold numerator weighted numeratorBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul, abs_mul, Finset.abs_prod, abs_of_pos (pow_pos (hlo.trans_le hx.1) t.card)]
  have hprod : ∏ j ∈ exceptIdx i \ t, |-(z j)| ≤ hi ^ (exceptIdx i \ t).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => ?_)
    rw [abs_neg, abs_of_pos (hlo.trans_le (hz j).1)]
    exact (hz j).2
  exact mul_le_mul (mul_le_mul_of_nonneg_right hprod (abs_nonneg _))
    (pow_le_pow_left₀ (hlo.le.trans hx.1) hx.2 _)
    (pow_nonneg (hlo.le.trans hx.1) _) (mul_nonneg
      (pow_nonneg (hlo.le.trans (hx.1.trans hx.2)) _) (abs_nonneg _))

def denominatorBound (k : Fin m → ℕ) (lo : ℝ) (r : Fin m) : ℝ :=
  (k r : ℝ) * |multip (expo k) (exceptIdx r) (expo k r)| * lo ^ expo k r

theorem denominator_pos {lo : ℝ} (hlo : 0 < lo) (k : Fin m → ℕ)
    (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k) (r : Fin m) :
    0 < denominatorBound k lo r := by
  have hp : multip (expo k) (exceptIdx r) (expo k r) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro he
    apply (mem_exceptIdx.mp hj) (hdistinct _)
    have he' : expo k r = expo k j := by exact_mod_cast he
    unfold expo at he'
    have := hk r
    have := hk j
    omega
  exact mul_pos (mul_pos (by exact_mod_cast hk r) (abs_pos.mpr hp)) (pow_pos hlo _)

theorem product_coefficient_bound {lo hi : ℝ} (hlo : 0 < lo) (k : Fin m → ℕ)
    (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k)
    (z c : Fin m → ℝ) (i r : Fin m) (hz : ∀ j, z j ∈ Icc lo hi)
    (hinj : Function.Injective z)
    (hzero : ∀ j, j ≠ i → gradTest k c (z j) = 0) :
    |c r| * |∏ j ∈ exceptIdx i, (z i - z j)| ≤ (numeratorBound (expo k) hi i r / denominatorBound k lo r)
        * |gradTest k c (z i)| := by
  obtain ⟨x, hx, heq⟩ := isolate_coefficient hlo k z c i r hz hinj hzero
  let P := ∏ j ∈ exceptIdx i, (z i - z j)
  have hprod := le_refl |P|
  have hden := denominator_pos hlo k hk hdistinct r
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  calc
    _ ≤ |c r| * |P| * denominatorBound k lo r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) hden.le
    _ ≤ |c r| * |P| * denominatorBound k x r := by
      unfold denominatorBound
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo.le hx.1 _) (by positivity))
        (by positivity)
    _ = |P * (c r * (k r : ℝ) * multip (expo k) (exceptIdx r) (expo k r) * x ^ expo k r)| := by
      unfold denominatorBound
      simp only [abs_mul, abs_pow, abs_of_pos (hlo.trans_le hx.1),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k r))]
      ring
    _ = |gradTest k c (z i) * numerator (expo k) z i (exceptIdx r) x| := congrArg abs heq
    _ ≤ _ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (numerator_bound hlo _ _ hz i r hx) (abs_nonneg _)

/-- A constant depending only on the exponent list and the fixed interval.
Summing bounds over all omitted rows removes dependence on the matched index. -/
def evaluationConstant (k : Fin m → ℕ) (lo hi : ℝ) : ℝ :=
  ∑ i, ∑ r, numeratorBound (expo k) hi i r / denominatorBound k lo r

theorem evaluation_constant_nonneg {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k) :
    0 ≤ evaluationConstant k lo hi := by
  have : 0 < hi := hlo.trans_le hhi
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ =>
    div_nonneg ?_ (denominator_pos hlo k hk hdistinct r).le
  exact Finset.sum_nonneg fun t _ => by positivity

theorem product_bound {lo hi : ℝ} (hlo : 0 < lo) (k : Fin m → ℕ)
    (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k)
    (z c : Fin m → ℝ) (i : Fin m) (hz : ∀ j, z j ∈ Icc lo hi)
    (hinj : Function.Injective z)
    (hzero : ∀ j, j ≠ i → gradTest k c (z j) = 0) :
    (∑ r, |c r|) * |∏ j ∈ exceptIdx i, (z i - z j)| ≤
      evaluationConstant k lo hi * |gradTest k c (z i)| := by
  have hhi : 0 < hi := hlo.trans_le ((hz i).1.trans (hz i).2)
  have hbound : (∑ r, numeratorBound (expo k) hi i r / denominatorBound k lo r) ≤
      evaluationConstant k lo hi := by
    refine Finset.single_le_sum (f := fun j =>
      ∑ r, numeratorBound (expo k) hi j r / denominatorBound k lo r) ?_ (Finset.mem_univ i)
    intro j _
    refine Finset.sum_nonneg fun r _ =>
      div_nonneg ?_ (denominator_pos hlo k hk hdistinct r).le
    exact Finset.sum_nonneg fun t _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbound (abs_nonneg _))
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ => product_coefficient_bound hlo k hk hdistinct z c i r hz hinj hzero

theorem evaluation_bound {lo hi : ℝ} (hlo : 0 < lo) (k : Fin m → ℕ)
    (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k) :
    EvaluationBound k lo hi (evaluationConstant k lo hi) := by
  intro s z c i hs hz hgap hzero
  have hinj : Function.Injective z := by
    intro j l he
    by_contra hne
    have h := hgap j l hne
    rw [he, sub_self, abs_zero] at h
    exact (not_le.mpr hs) h
  refine le_trans ?_ (product_bound hlo k hk hdistinct z c i hz hinj hzero)
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Finset.abs_prod, ← card_exceptIdx i, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => hs.le) fun j hj =>
    hgap i j (Ne.symm (mem_exceptIdx.mp hj))

end Euler

section Global
open Polynomial

/-- Division by the linear factors at the distinct nodes. -/
theorem factor_nodes (z : Fin m → ℝ) (S : Finset (Fin m)) (p : Polynomial ℝ)
    (hd : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → z j ≠ z l)
    (hz : ∀ j ∈ S, p.eval (z j) = 0) :
    ∃ q : Polynomial ℝ, ∀ x, p.eval x = (∏ j ∈ S, (x - z j)) * q.eval x := by
  induction S using Finset.induction_on generalizing p with
  | empty => exact ⟨p, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨p', hp⟩ := (Polynomial.dvd_iff_isRoot.mpr
      (show IsRoot p (z j) from hz j (Finset.mem_insert_self _ _)))
    have hS : ∀ l ∈ S, p'.eval (z l) = 0 := by
      intro l hl
      have he := hz l (Finset.mem_insert_of_mem hl)
      rw [hp, eval_mul, eval_sub, eval_X, eval_C] at he
      exact (mul_eq_zero.mp he).resolve_left
        (sub_ne_zero.mpr (hd l (Finset.mem_insert_of_mem hl) j (Finset.mem_insert_self _ _)
          (fun h => hj (h ▸ hl))))
    obtain ⟨q, hq⟩ := ih p' (fun r hr l hl => hd r (Finset.mem_insert_of_mem hr)
      l (Finset.mem_insert_of_mem hl)) hS
    refine ⟨q, fun x => ?_⟩
    rw [hp, eval_mul, eval_sub, eval_X, eval_C, hq, Finset.prod_insert hj, mul_assoc]

/-- A uniform lower bound away from finitely many nodes extends by continuity. -/
theorem fill_nodes {lo hi L V : ℝ} (q : Polynomial ℝ) (z : Fin m → ℝ)
    (h : ∀ x ∈ Ioo lo hi, (∀ j, x ≠ z j) → L ≤ V * |q.eval x|) :
    ∀ x ∈ Ioo lo hi, L ≤ V * |q.eval x| := by
  intro x hx
  by_contra! hbad
  have hop : IsOpen (Ioo lo hi ∩ {t : ℝ | V * |q.eval t| < L}) :=
    isOpen_Ioo.inter (isOpen_lt (continuous_const.mul q.continuous.abs) continuous_const)
  obtain ⟨δ, hδ, hδx⟩ := Metric.isOpen_iff.mp hop x ⟨hx, hbad⟩
  have hsub : Ioo x (x + δ) ⊆ Set.range z := by
    intro t ht
    have ht' := hδx (show t ∈ Metric.ball x δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2])
    by_contra he
    exact (not_le.mpr ht'.2) (h t ht'.1 (fun j hj => he ⟨j, hj.symm⟩))
  exact (Set.Ioo_infinite (show x < x + δ by linarith)) ((Set.finite_range z).subset hsub)

theorem nonvanishing_quotient {lo hi : ℝ} (hlo : 0 < lo) (k : Fin m → ℕ)
    (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k)
    (z c : Fin m → ℝ) (i : Fin m) (hz : ∀ j, j ≠ i → z j ∈ Icc lo hi)
    (hinj : ∀ j l, j ≠ i → l ≠ i → j ≠ l → z j ≠ z l)
    (hzero : ∀ j, j ≠ i → gradTest k c (z j) = 0) :
    ∃ q : Polynomial ℝ,
      (∀ x, gradTest k c x = (∏ j ∈ exceptIdx i, (x - z j)) * q.eval x) ∧
      (∀ x ∈ Ioo lo hi, (∑ r, |c r|) ≤ evaluationConstant k lo hi * |q.eval x|) := by
  let p := ∑ j, C (c j * (k j : ℝ)) * (X : Polynomial ℝ) ^ (k j - 1)
  have hp : ∀ x, gradTest k c x = p.eval x := by
    intro x
    simp [p, gradTest, eval_finset_sum, mul_assoc]
  obtain ⟨q, hq⟩ := factor_nodes z (exceptIdx i) p
    (fun j hj l hl => hinj j l (mem_exceptIdx.mp hj) (mem_exceptIdx.mp hl))
    (fun j hj => (hp _).symm.trans (hzero j (mem_exceptIdx.mp hj)))
  refine ⟨q, fun x => (hp x).trans (hq x), fill_nodes q z ?_⟩
  intro x hx hxz
  let w := Function.update z i x
  have hw : ∀ j, j ≠ i → w j = z j := fun j hj => Function.update_of_ne hj _ _
  have hwi : w i = x := Function.update_self _ _ _
  have hwI : ∀ j, w j ∈ Icc lo hi := by
    intro j
    by_cases h : j = i
    · rw [h, hwi]; exact ⟨hx.1.le, hx.2.le⟩
    · rw [hw j h]; exact hz j h
  have hwj : Function.Injective w := by
    intro j l he
    by_contra hjl
    by_cases hj : j = i
    · subst j; rw [hwi, hw l (Ne.symm hjl)] at he; exact hxz _ he
    by_cases hl : l = i
    · subst l; rw [hwi, hw j hj] at he; exact hxz _ he.symm
    rw [hw j hj, hw l hl] at he
    exact hinj _ _ hj hl hjl he
  have hb := product_bound hlo k hk hdistinct w c i hwI hwj
    (fun j hj => by rw [hw j hj, hzero j hj])
  have hP : (∏ j ∈ exceptIdx i, (x - w j)) = ∏ j ∈ exceptIdx i, (x - z j) :=
    Finset.prod_congr rfl fun j hj => by rw [hw j (mem_exceptIdx.mp hj)]
  rw [hwi, hP, hp, hq, abs_mul, mul_comm _ |q.eval x|, ← mul_assoc] at hb
  exact le_of_mul_le_mul_right hb (abs_pos.mpr
    (Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hxz j)))

def line (a b t : ℝ) : ℝ := b + t * (a - b)

theorem line_inside {a b t : ℝ} (hne : a ≠ b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    line a b t ∈ Ioo (min a b) (max a b) := by
  unfold line
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor <;> nlinarith [ht.1, ht.2]

theorem line_clearance {a b t y : ℝ} (ht : t ∈ Ioo (1/3 : ℝ) (2/3))
    (hy : y ∉ Ioo (min a b) (max a b)) :
    |a - b| / 3 ≤ |line a b t - y| := by
  unfold line
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h] at hy
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases hy with h' | h'
    · apply le_trans _ (le_abs_self _)
      nlinarith [ht.1, ht.2]
    · apply le_trans _ (neg_le_abs _)
      nlinarith [ht.1, ht.2]
  · rw [min_eq_right h, max_eq_left h] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases hy with h' | h'
    · apply le_trans _ (le_abs_self _)
      nlinarith [ht.1, ht.2]
    · apply le_trans _ (neg_le_abs _)
      nlinarith [ht.1, ht.2]

theorem increment (k : Fin m → ℕ) (c : Fin m → ℝ) (a b u v : ℝ) (huv : u < v) :
    ∃ t ∈ Ioo u v, test k c (line a b v) - test k c (line a b u) =
      (gradTest k c (line a b t) * (a - b)) * (v - u) := by
  have hd : ∀ t, HasDerivAt (test k c ∘ line a b) (gradTest k c (line a b t) * (a - b)) t := by
    intro t
    have hl : HasDerivAt (line a b) (a - b) t := by
      simpa only [zero_add, one_mul] using
        (hasDerivAt_const t b).add ((hasDerivAt_id' t).mul_const (a - b))
    exact (test_derivative k c (line a b t)).comp t hl
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope _
    (fun t => gradTest k c (line a b t) * (a - b)) huv
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  exact ⟨t, ht, ((eq_div_iff (sub_ne_zero.mpr huv.ne')).mp h).symm⟩

theorem align_test {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (k : Fin m → ℕ)
    (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k)
    (z : Fin m → ℝ) (i : Fin m) (hz : ∀ j, j ≠ i → z j ∈ Icc lo (hi+1))
    (hinj : ∀ j l, j ≠ i → l ≠ i → j ≠ l → z j ≠ z l)
    (σ : ℝ) (hσ : |σ| = 1) :
    ∃ (c : Fin m → ℝ) (w : ℝ), 0 < ∑ r, |c r| ∧ |w| = 1 ∧
      ∀ x ∈ Icc lo hi,
        ((∑ r, |c r|) * |∏ j ∈ exceptIdx i, (x - z j)| ≤
          evaluationConstant k (lo/2) (hi+2) * |gradTest k c x|) ∧
        (∀ D : ℝ, 0 < D * (σ * ∏ j ∈ exceptIdx i, (x - z j)) →
          0 < w * (gradTest k c x * D)) := by
  obtain ⟨c, hc, hc0⟩ := dual_test k z z i
  have hpos : 0 < ∑ r, |c r| := by
    obtain ⟨r, hr⟩ : ∃ r, c r ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    exact Finset.sum_pos' (fun r _ => abs_nonneg _) ⟨r, Finset.mem_univ r, abs_pos.mpr hr⟩
  obtain ⟨q, hq, hQ⟩ := nonvanishing_quotient (lo := lo / 2) (hi := hi + 2)
    (by linarith) k hk hdistinct z c i
    (fun j hj => ⟨by linarith [(hz j hj).1], by linarith [(hz j hj).2]⟩)
    hinj (fun j hj => by simpa [secant] using hc0 j hj)
  have hQ' : ∀ x ∈ Icc lo hi, (∑ r, |c r|) ≤ evaluationConstant k (lo/2) (hi+2) * |q.eval x| :=
    fun x hx => hQ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hnz : ∀ x ∈ Icc lo hi, q.eval x ≠ 0 := by
    intro x hx he
    have h := hQ' x hx
    rw [he, abs_zero, mul_zero] at h
    exact (not_le.mpr hpos) h
  have hsign : ∃ τ : ℝ, |τ| = 1 ∧ ∀ x ∈ Icc lo hi, 0 < τ * q.eval x := by
    rcases lt_or_gt_of_ne (hnz lo ⟨le_rfl, hhi⟩) with h | h
    · refine ⟨-1, by simp, fun x hx => ?_⟩
      apply lt_of_not_ge
      intro hbad
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx.1 q.continuousOn
        (show (0 : ℝ) ∈ Icc (q.eval lo) (q.eval x) from ⟨h.le, by linarith⟩)
      exact hnz y ⟨hy.1, hy.2.trans hx.2⟩ hy0
    · refine ⟨1, by simp, fun x hx => ?_⟩
      apply lt_of_not_ge
      intro hbad
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1 q.continuousOn
        (show (0 : ℝ) ∈ Icc (q.eval x) (q.eval lo) from ⟨by linarith, h.le⟩)
      exact hnz y ⟨hy.1, hy.2.trans hx.2⟩ hy0
  obtain ⟨τ, hτ, hτp⟩ := hsign
  refine ⟨c, σ * τ, hpos, by rw [abs_mul, hτ, hσ, mul_one], fun x hx => ?_⟩
  rw [hq, abs_mul]
  constructor
  · rw [mul_comm _ |q.eval x|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hQ' x hx) (abs_nonneg _)
  · intro D hD
    convert mul_pos hD (hτp x hx) using 1
    ring

/-- A sign-aligned derivative makes every matching increment nonnegative. -/
theorem increment_nonneg (k : Fin m → ℕ) (c : Fin m → ℝ) (a b w : ℝ)
    (hp : ∀ x ∈ Ioo (min a b) (max a b), 0 < w * (gradTest k c x * (a - b)))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    0 ≤ w * (test k c (line a b v) - test k c (line a b u)) := by
  by_cases h : a = b
  · subst a; simp [line]
  obtain ⟨t, ht, ht'⟩ := increment k c a b u v huv
  rw [ht', ← mul_assoc]
  exact (mul_pos (hp _ (line_inside h ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩))
    (sub_pos.mpr huv)).le

theorem increment_all (k : Fin m → ℕ) (c : Fin m → ℝ) (a b w : ℝ)
    (hp : ∀ x ∈ Ioo (min a b) (max a b), 0 < w * (gradTest k c x * (a - b))) :
    0 ≤ w * (test k c a - test k c b) := by
  simpa [line] using increment_nonneg k c a b w hp (u := 0) (v := 1) le_rfl zero_lt_one le_rfl

/-- On the middle third of the interval, all m-1 factors are separated
from zero by at least one third of the interval length. -/
theorem middle_third {L V : ℝ} (hm : 0 < m) (k : Fin m → ℕ) (c : Fin m → ℝ) (a b w : ℝ)
    (z : Fin m → ℝ) (i : Fin m) (hw : |w| = 1) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hz : ∀ j ∈ exceptIdx i, z j ∉ Ioo (min a b) (max a b))
    (hp : ∀ x ∈ Ioo (min a b) (max a b), 0 < w * (gradTest k c x * (a - b)))
    (hmag : ∀ x ∈ Ioo (min a b) (max a b),
      L * |∏ j ∈ exceptIdx i, (x - z j)| ≤ V * |gradTest k c x|) :
    L * (|a - b| / 3) ^ m ≤ V * (w * (test k c a - test k c b)) := by
  by_cases hab : a = b
  · subst a; simp [zero_pow hm.ne']
  obtain ⟨t, ht, he⟩ := increment k c a b (1/3) (2/3) (by norm_num)
  have hx := line_inside hab (show t ∈ Ioo (0 : ℝ) 1 by
    constructor <;> linarith [ht.1, ht.2])
  have hprod : (|a - b| / 3) ^ (m - 1) ≤ |∏ j ∈ exceptIdx i, (line a b t - z j)| := by
    rw [Finset.abs_prod, ← card_exceptIdx i, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun j hj =>
      line_clearance ht (hz j hj)
  have hmid : L * (|a - b| / 3) ^ (m - 1) ≤ V * |gradTest k c (line a b t)| :=
    (mul_le_mul_of_nonneg_left hprod hL).trans (hmag _ hx)
  have halign : |gradTest k c (line a b t)| * |a - b| =
      w * (gradTest k c (line a b t) * (a - b)) := by
    have h := abs_of_pos (hp _ hx)
    rw [abs_mul, hw, one_mul, abs_mul] at h
    exact h
  have hleft := increment_nonneg k c a b w hp (u := 0) (v := 1/3)
    le_rfl (by norm_num) (by norm_num)
  have hright := increment_nonneg k c a b w hp (u := 2/3) (v := 1)
    (by norm_num) (by norm_num) le_rfl
  rw [show line a b 0 = b by simp [line]] at hleft
  rw [show line a b 1 = a by simp [line]] at hright
  calc
    _ = L * (|a - b| / 3) ^ (m - 1) * (|a - b| / 3) := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
    _ ≤ V * |gradTest k c (line a b t)| * (|a - b| / 3) :=
      mul_le_mul_of_nonneg_right hmid (by positivity)
    _ = V * (|gradTest k c (line a b t)| * |a - b|) / 3 := by ring
    _ = V * (w * (test k c (line a b (2/3)) - test k c (line a b (1/3)))) := by
      rw [halign, he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hV

def powerConstant (k : Fin m → ℕ) (lo hi : ℝ) : ℝ :=
  3 ^ m * evaluationConstant k (lo/2) (hi+2)

/-- Lemma on uniform inversion of positive power sums, in its equivalent
m-th-power form. No spacing requirement is used, and exponents need only be
distinct and positive. Both lists use their sorted representatives. -/
theorem uniform_power_inverse {lo hi ε : ℝ} (hm : 0 < m) (hlo : 0 < lo)
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k)
    (a b : Fin m → ℝ) (ha : ∀ j, a j ∈ Icc lo hi) (hb : ∀ j, b j ∈ Icc lo hi)
    (hsa : Monotone a) (hsb : Monotone b)
    (hmom : ∀ r, |(∑ j, a j ^ k r) - (∑ j, b j ^ k r)| ≤ ε)
    (i : Fin m) : |a i - b i| ^ m ≤ powerConstant k lo hi * ε := by
  have hhi := (ha i).1.trans (ha i).2
  let V := evaluationConstant k (lo/2) (hi+2)
  have hV : 0 ≤ V := evaluation_constant_nonneg (by linarith) (by linarith) k hk hdistinct
  obtain ⟨z, σ, hσ, hz, hinj, hsign⟩ := Nodes.signed_nodes hm a b ha hb hsa hsb i
  obtain ⟨c, w, hpos, hw, htest⟩ := align_test hlo hhi k hk hdistinct z i hz hinj σ hσ
  have hI : ∀ j, Ioo (min (a j) (b j)) (max (a j) (b j)) ⊆ Icc lo hi := by
    intro j x hx
    exact ⟨(le_min (ha j).1 (hb j).1).trans hx.1.le,
      hx.2.le.trans (max_le (ha j).2 (hb j).2)⟩
  have hp : ∀ j, ∀ x ∈ Ioo (min (a j) (b j)) (max (a j) (b j)),
      0 < w * (gradTest k c x * (a j - b j)) :=
    fun j x hx => (htest x (hI j hx)).2 _ (hsign j x hx)
  have hclear : ∀ j ∈ exceptIdx i, z j ∉ Ioo (min (a i) (b i)) (max (a i) (b i)) := by
    intro j hj hbad
    have h := hsign i _ hbad
    have hzero : ∏ l ∈ Finset.univ.erase i, (z j - z l) = 0 :=
      Finset.prod_eq_zero (show j ∈ Finset.univ.erase i from hj) (sub_self _)
    rw [hzero, mul_zero, mul_zero] at h
    exact lt_irrefl _ h
  have hmiddle := middle_third hm k c (a i) (b i) w z i hw hpos.le hV hclear (hp i)
    (fun x hx => (htest x (hI i hx)).1)
  have hsum : w * (test k c (a i) - test k c (b i)) ≤ (∑ r, |c r|) * ε := by
    have h := Finset.single_le_sum (f := fun j => w * (test k c (a j) - test k c (b j)))
      (fun j _ => increment_all k c _ _ w (hp j)) (Finset.mem_univ i)
    rw [← Finset.mul_sum] at h
    refine h.trans ((le_abs_self _).trans ?_)
    rw [abs_mul, hw, one_mul]
    exact dual_discrepancy k a b c hmom
  have hfinal : (|a i - b i| / 3) ^ m ≤ V * ε := by
    apply le_of_mul_le_mul_left _ hpos
    exact hmiddle.trans ((mul_le_mul_of_nonneg_left hsum hV).trans_eq (by ring))
  rw [div_pow, div_le_iff₀ (by positivity)] at hfinal
  exact hfinal.trans_eq (by change V * ε * 3 ^ m = 3 ^ m * V * ε; ring)

end Global

section Combined

variable {X : Type*} [PseudoMetricSpace X]

def separatedConstant (k : Fin m → ℕ) (lo hi κ : ℝ) : ℝ :=
  max ((8 / κ) ^ (m - 1) * powerConstant k lo hi)
    ((2 / κ) ^ (m - 1) * evaluationConstant k lo hi)

/-- The two constants are independent of both lists and their separation. -/
def inverseConstant (k : Fin m → ℕ) (lo hi κ : ℝ) : ℝ :=
  max ((powerConstant k lo hi) ^ (m : ℝ)⁻¹) (separatedConstant k lo hi κ)

/-- Lemma on separated matching for sorted lists. Assumptions are exactly
positivity, distinct powers, bounded intervals, a gap within the first
factor list, all cross-list inequalities and the moment discrepancy bound. -/
theorem sorted_inverse {lo hi ε κ Δ : ℝ} (hm : 0 < m) (hlo : 0 < lo)
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k)
    (a b : Fin m → ℝ) (ha : ∀ j, a j ∈ Icc lo hi) (hb : ∀ j, b j ∈ Icc lo hi)
    (hsa : Monotone a) (hsb : Monotone b)
    (A B : Fin m → X) (hκ : 0 < κ) (hΔ : 0 < Δ)
    (hsep : ∀ i j, i ≠ j → Δ ≤ dist (A i) (A j))
    (hcross : ∀ i j, κ * dist (A i) (B j) ≤ |a i - b j|)
    (hmom : ∀ r, |(∑ j, a j ^ k r) - (∑ j, b j ^ k r)| ≤ ε) :
    ∀ j, |a j - b j| ≤ inverseConstant k lo hi κ *
      min (ε ^ (m : ℝ)⁻¹) (ε / Δ ^ (m - 1)) := by
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun j => |a j - b j|) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hhi := (ha i).1.trans (ha i).2
  have hV := evaluation_constant_nonneg hlo hhi k hk hdistinct
  have hG : 0 ≤ powerConstant k lo hi := mul_nonneg (by positivity)
    (evaluation_constant_nonneg (by linarith) (by linarith) k hk hdistinct)
  have hε := (abs_nonneg _).trans (hmom i)
  have h := separated_matching hm hκ hΔ hε hsep hcross
    (fun j => hmax j (Finset.mem_univ j)) i rfl ha hb hmom
    (uniform_power_inverse hm hlo k hk hdistinct a b ha hb hsa hsb hmom i)
    hV (evaluation_bound hlo k hk hdistinct)
  rw [Real.mul_rpow hG hε, mul_div_assoc] at h
  intro j
  refine (hmax j (Finset.mem_univ j)).trans (h.trans ?_)
  unfold inverseConstant
  rcases le_total (ε ^ (m : ℝ)⁻¹) (ε / Δ ^ (m - 1)) with hle | hle
  · rw [min_eq_left hle]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hε _))
  · rw [min_eq_right hle]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity))

theorem global_sorted {lo hi ε : ℝ} (hm : 0 < m) (hlo : 0 < lo)
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k)
    (a b : Fin m → ℝ) (ha : ∀ j, a j ∈ Icc lo hi) (hb : ∀ j, b j ∈ Icc lo hi)
    (hsa : Monotone a) (hsb : Monotone b)
    (hmom : ∀ r, |(∑ j, a j ^ k r) - (∑ j, b j ^ k r)| ≤ ε) (i : Fin m) :
    |a i - b i| ≤ (powerConstant k lo hi) ^ (m : ℝ)⁻¹ * ε ^ (m : ℝ)⁻¹ := by
  have hhi := (ha i).1.trans (ha i).2
  have hG : 0 ≤ powerConstant k lo hi := mul_nonneg (by positivity)
    (evaluation_constant_nonneg (by linarith) (by linarith) k hk hdistinct)
  have hε := (abs_nonneg _).trans (hmom i)
  rw [← Real.mul_rpow hG hε, Real.le_rpow_inv_iff_of_pos (abs_nonneg _)
    (mul_nonneg hG hε) (by exact_mod_cast hm : 0 < (m : ℝ)), Real.rpow_natCast]
  exact uniform_power_inverse hm hlo k hk hdistinct a b ha hb hsa hsb hmom i

/-- The pairing obtained by sorting both lists. -/
def pairing (a b : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  (Tuple.sort a).symm.trans (Tuple.sort b)

theorem sorted_moments (a : Fin m → ℝ) (n : ℕ) :
    ∑ j, (a ∘ Tuple.sort a) j ^ n = ∑ j, a j ^ n :=
  Equiv.sum_comp (Tuple.sort a) (fun i => a i ^ n)

/-- Positive power-sum inversion for arbitrary lists after an explicit
permutation, including repeated entries. -/
theorem power_inverse {lo hi ε : ℝ} (hm : 0 < m) (hlo : 0 < lo)
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k)
    (a b : Fin m → ℝ) (ha : ∀ j, a j ∈ Icc lo hi) (hb : ∀ j, b j ∈ Icc lo hi)
    (hmom : ∀ r, |(∑ j, a j ^ k r) - (∑ j, b j ^ k r)| ≤ ε) (i : Fin m) :
    |a i - b (pairing a b i)| ≤ (powerConstant k lo hi) ^ (m : ℝ)⁻¹ * ε ^ (m : ℝ)⁻¹ := by
  have h := global_sorted hm hlo k hk hdistinct (a ∘ Tuple.sort a) (b ∘ Tuple.sort b)
    (fun j => ha _) (fun j => hb _) (Tuple.monotone_sort a) (Tuple.monotone_sort b)
    (ε := ε) (fun r => by rw [sorted_moments, sorted_moments]; exact hmom r)
    ((Tuple.sort a).symm i)
  simpa only [pairing, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using h

/-- Separated scalar matching with the *same* sorting permutation as the
global result. The gap only applies to the original factor list A. -/
theorem separated_inverse {lo hi ε κ Δ : ℝ} (hm : 0 < m) (hlo : 0 < lo)
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j) (hdistinct : Function.Injective k)
    (a b : Fin m → ℝ) (ha : ∀ j, a j ∈ Icc lo hi) (hb : ∀ j, b j ∈ Icc lo hi)
    (A B : Fin m → X) (hκ : 0 < κ) (hΔ : 0 < Δ)
    (hsep : ∀ i j, i ≠ j → Δ ≤ dist (A i) (A j))
    (hcross : ∀ i j, κ * dist (A i) (B j) ≤ |a i - b j|)
    (hmom : ∀ r, |(∑ j, a j ^ k r) - (∑ j, b j ^ k r)| ≤ ε) (i : Fin m) :
    |a i - b (pairing a b i)| ≤ inverseConstant k lo hi κ *
      min (ε ^ (m : ℝ)⁻¹) (ε / Δ ^ (m - 1)) := by
  have h := sorted_inverse hm hlo k hk hdistinct (a ∘ Tuple.sort a) (b ∘ Tuple.sort b)
    (fun j => ha _) (fun j => hb _) (Tuple.monotone_sort a) (Tuple.monotone_sort b)
    (A ∘ Tuple.sort a) (B ∘ Tuple.sort b) hκ hΔ
    (fun _ _ hj => hsep _ _ ((Tuple.sort a).injective.ne hj))
    (fun _ _ => hcross _ _) (ε := ε)
    (fun r => by rw [sorted_moments, sorted_moments]; exact hmom r) ((Tuple.sort a).symm i)
  simpa only [pairing, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using h

/-- Uniformity over all choices k_j ≤ 2m+1. No denominator bound is
required for the unused exponent lists in the finite maximum. -/
theorem uniform_constants (m : ℕ) (lo hi κ : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ k : Fin m → ℕ, (∀ j, k j ≤ 2*m+1) →
      inverseConstant k lo hi κ ≤ U := by
  classical
  let F := fun v : Fin m → Fin (2*m+2) =>
    inverseConstant (fun j => (v j).val) lo hi κ
  obtain ⟨p, _, h⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  refine ⟨max 1 (F p), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k hk
  let v : Fin m → Fin (2*m+2) := fun i => ⟨k i, Nat.lt_succ_of_le (hk i)⟩
  exact (h v (Finset.mem_univ _)).trans (le_max_right _ _)

theorem uniform_factors {lo hi κ E : ℝ} (hm : 0 < m) (hlo : 0 < lo)
    (hκ : 0 < κ) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A B : Fin m → X) (a b : Fin m → ℝ) (k : Fin m → ℕ) (δ Δ : ℝ),
      0 ≤ δ → (∀ j, 0 < k j) → (∀ j, k j ≤ 2*m+1) → Function.Injective k →
      (∀ j, a j ∈ Icc lo hi) → (∀ j, b j ∈ Icc lo hi) →
      (∀ i j, i ≠ j → Δ ≤ dist (A i) (A j)) →
      (∀ i j, κ * dist (A i) (B j) ≤ |a i - b j|) →
      (∀ r, |(∑ j, a j ^ k r) - (∑ j, b j ^ k r)| ≤ E * δ) →
      ∃ π : Equiv.Perm (Fin m),
        (∀ j, dist (A j) (B (π j)) ≤ C * δ ^ (1 / (m : ℝ))) ∧
        (0 < Δ → ∀ j, dist (A j) (B (π j)) ≤ (C / Δ ^ (m-1)) * δ) := by
  obtain ⟨U, hU, hu⟩ := uniform_constants m lo hi κ
  let R := max (E ^ (m : ℝ)⁻¹) E
  have hR : 0 ≤ R := hE.trans (le_max_right _ _)
  refine ⟨U * R / κ, by positivity, ?_⟩
  intro A B a b k δ Δ hδ hk hbnd hinj ha hb hsep hcross hmom
  have hkc := hu k hbnd
  refine ⟨pairing a b, fun i => ?_, fun hΔ i => ?_⟩
  · have h := power_inverse hm hlo k hk hinj a b ha hb hmom i
    rw [Real.mul_rpow hE hδ, ← mul_assoc] at h
    rw [one_div, div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm]
    refine (hcross _ _).trans (h.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((le_max_left _ _).trans hkc) (le_max_left _ _)
        (Real.rpow_nonneg hE _) hU.le) (Real.rpow_nonneg hδ _)
  · have h := separated_inverse hm hlo k hk hinj a b ha hb A B hκ hΔ hsep hcross hmom i
    have h' := h.trans (mul_le_mul_of_nonneg_right hkc
      (le_min (Real.rpow_nonneg (mul_nonneg hE hδ) _) (by positivity)))
    rw [show U * R / κ / Δ ^ (m-1) * δ = (U * (R * δ / Δ ^ (m-1))) / κ by ring,
        le_div_iff₀ hκ, mul_comm]
    exact (hcross _ _).trans (h'.trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ) (by positivity))) hU.le))

/-- A projected list may depend on the pair of parameters. Both the
Lipschitz constant on the feature side and the resulting inverse constants
are uniform over that choice. -/
theorem inverse_from_projections
    {Θ F Y : Type*} [MetricSpace F] [MetricSpace Y]
    {lo hi κ E L : ℝ} (hm : 0 < m) (hlo : 0 < lo)
    (hκ : 0 < κ) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (A : Θ → Fin m → X) (b : Θ → F) (T : Θ → Y) (gap : Θ → ℝ)
    (hlift : ∀ θ u (π : Equiv.Perm (Fin m)) (R : ℝ),
      (∀ j, dist (A θ j) (A u (π j)) ≤ R) → dist (T θ) (T u) ≤ L * R)
    (hgap : ∀ θ i j, i ≠ j → gap θ ≤ dist (A θ i) (A θ j))
    (hproj : ∀ θ u, ∃ (a a' : Fin m → ℝ) (k : Fin m → ℕ),
      (∀ j, 0 < k j) ∧ (∀ j, k j ≤ 2*m+1) ∧ Function.Injective k ∧
      (∀ j, a j ∈ Icc lo hi) ∧ (∀ j, a' j ∈ Icc lo hi) ∧
      (∀ i j, κ * dist (A θ i) (A u j) ≤ |a i - a' j|) ∧
      (∀ r, |(∑ j, a j ^ k r) - (∑ j, a' j ^ k r)| ≤ E * dist (b θ) (b u))) :
    ∃ C : ℝ, 0 ≤ C ∧ Upper.Inverse b T gap m C := by
  obtain ⟨C, hC, hc⟩ := uniform_factors (X := X) (hi := hi) hm hlo hκ hE
  have hpair (θ u : Θ) : ∃ π : Equiv.Perm (Fin m),
      (∀ j, dist (A θ j) (A u (π j)) ≤ C * dist (b θ) (b u) ^ (1 / (m : ℝ))) ∧
      (0 < gap θ → ∀ j, dist (A θ j) (A u (π j)) ≤ (C / gap θ ^ (m-1)) * dist (b θ) (b u)) := by
    obtain ⟨a, a', k, hk, hbnd, hinj, ha, ha', he, hs⟩ := hproj θ u
    exact hc (A θ) (A u) a a' k _ _ dist_nonneg hk hbnd hinj ha ha' (hgap θ) he hs
  refine ⟨L*C, mul_nonneg hL hC, ⟨?_, ?_⟩⟩
  · intro θ u
    obtain ⟨π, hp, _⟩ := hpair θ u
    rw [mul_assoc]
    exact hlift θ u π _ hp
  · intro θ hθ u
    obtain ⟨π, _, hp⟩ := hpair θ u
    rw [mul_div_assoc, mul_assoc]
    exact hlift θ u π _ (hp hθ)

end Combined

section Direct
open Directions Cumulants
open scoped RealInnerProductSpace

variable {n : ℕ}

def projectedSum (v : Vec n) (D : Fin m → Vec n) (k : ℕ) :=
  ∑ j, (⟪v,D j⟫ ^ 2) ^ k

theorem projected_bound {G : ℝ} (v : Vec n) (D : Fin m → Vec n)
    (h : ∀ j, ⟪v,D j⟫ ^ 2 ≤ G ^ 2) {k : ℕ} (hk : k ≤ 2*m+1) :
    |projectedSum v D k| ≤ (m : ℝ) * (1+G^2)^(2*m+1) := by
  unfold projectedSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, (1+G^2)^(2*m+1) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
      exact (pow_le_pow_left₀ (sq_nonneg _) ((h j).trans (by linarith)) k).trans
        (pow_le_pow_right₀ (by linarith [sq_nonneg G]) hk)
    _ = _ := by simp

/-- Direct-bank inverse: after activation and directional cumulant control,
all choices of exponents, directions, pairings and constants are resolved.
The target map only needs the metric comparison with any factor matching. -/
theorem direct_inverse {Θ F Y : Type*} [MetricSpace F] [MetricSpace Y]
    {g G L C H : ℝ} {P : Set ℝ} (hP : IsCompact P) (hne : P.Nonempty)
    (hp : P ⊆ Ioo (0 : ℝ) 1) (hm : 0 < m) (hn : 0 < n)
    (hg : 0 < g) (hL : 0 ≤ L) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (t : Fin (directCount m n) → ℝ) (ht : Function.Injective t)
    (D : Θ → Fin m → Vec n) (p : Θ → ℝ) (b : Θ → F) (T : Θ → Y) (gap : Θ → ℝ)
    (hD : ∀ θ j, ‖D θ j‖ ∈ Icc g G) (hact : ∀ θ, p θ ∈ P)
    (hlift : ∀ θ u (π : Equiv.Perm (Fin m)) (R : ℝ),
      (∀ j, dist (factor (D θ j)) (factor (D u (π j))) ≤ R) → dist (T θ) (T u) ≤ L * R)
    (hgap : ∀ θ i j, i ≠ j → gap θ ≤ dist (factor (D θ i)) (factor (D θ j)))
    (hprob : ∀ θ u, |p u - p θ| ≤ H * dist (b θ) (b u))
    (hcumulant : ∀ θ u r (k : ℕ), 2 ≤ k → k ≤ 2*m+1 →
      let v := unitRow n (t r)
      |A k (p θ) * projectedSum v (D θ) k - A k (p u) * projectedSum v (D u) k|
       ≤ C * dist (b θ) (b u)) :
    ∃ K : ℝ, 0 ≤ K ∧ Upper.Inverse b T gap m K := by
  obtain ⟨β, hβ, hbank⟩ := direct_bank hn hm ht
  obtain ⟨E, hE, hselected⟩ := selected_bound hP hne hp m
    (B := (m : ℝ) * (1+G^2)^(2*m+1)) (by positivity) hC hH
  refine inverse_from_projections (lo := β^2*g^2) (hi := G^2) (κ := β^2)
    hm (by positivity) (by positivity) hE hL (fun θ i => factor (D θ i))
    b T gap hlift hgap ?_
  intro θ u
  obtain ⟨r, _, ha, ha', hedge⟩ := hbank g G hg (D θ) (D u) (hD θ) (hD u)
  let v := unitRow n (t r)
  let k : Fin m → ℕ := fun j => chooseOrder (j.val+1) (p θ)
  have hk (j : Fin m) : 2 ≤ k j ∧ 2 * k j ≤ 4*m + 2 :=
    choice_bounds (Nat.succ_pos _) j.isLt (p θ)
  refine ⟨(fun j => ⟪v,D θ j⟫ ^ 2), (fun j => ⟪v,D u j⟫ ^ 2), k,
    fun j => (by have := hk j; omega), fun j => (by have := hk j; omega),
    ?_, ha, ha', hedge, ?_⟩
  · intro i j hij
    exact Fin.ext (Nat.succ.inj ((choice_strictMono (p θ)).injective hij))
  · intro j
    exact hselected (p θ) (hact θ) (p u) (hact u) _ (projectedSum v (D θ))
      (projectedSum v (D u)) (hprob θ u) (fun _ _ h => projected_bound v _ (fun i => (ha' i).2) h)
      (hcumulant θ u r) (j.val+1) (Nat.succ_pos _) j.isLt
end Direct

end Calibration.Matching
