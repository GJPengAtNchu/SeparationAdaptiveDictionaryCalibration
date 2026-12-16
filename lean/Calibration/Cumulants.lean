import Calibration.Moments
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Bernoulli cumulants and one-sided selection

For Section 3, this module identifies the cumulant polynomial with the
corresponding derivative of the Bernoulli log-MGF. Repeated use of Rolle
and a degree count give simple roots and preclude a simultaneous interior
zero at consecutive orders. This permits a uniform choice on any compact
activation set. The power-sum estimate takes the directional cumulant
identities and their perturbation bounds as inputs.
-/

noncomputable section
namespace Calibration.Cumulants
open Set Polynomial

/-- Bernoulli cumulant generating function. -/
def psi (p u : ℝ) := Real.log (1-p+p*Real.exp u)

/-- Exponentially tilted success probability. -/
def tilt (p u : ℝ) := p*Real.exp u / (1-p+p*Real.exp u)

/-- Cumulant polynomials indexed by the actual derivative order. -/
def κ : ℕ → ℝ[X]
  | 0 => 0
  | 1 => X
  | n + 2 => (X * (1-X)) * (κ (n+1)).derivative

theorem deriv_psi {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (psi p) (tilt p u) u := by
  have hn := add_pos (sub_pos.mpr hp.2) (mul_pos hp.1 (Real.exp_pos u))
  exact (((Real.hasDerivAt_exp u).const_mul p).const_add (1-p)).log hn.ne'

theorem deriv_tilt {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (tilt p) (tilt p u * (1 - tilt p u)) u := by
  have hn := add_pos (sub_pos.mpr hp.2) (mul_pos hp.1 (Real.exp_pos u))
  have h := (Real.hasDerivAt_exp u).const_mul p
  have hd := h.div (h.const_add (1-p)) hn.ne'
  have he : (p*Real.exp u * (1-p+p*Real.exp u) - p*Real.exp u*(p*Real.exp u)) /
      (1-p+p*Real.exp u)^2 = tilt p u * (1-tilt p u) := by
    unfold tilt
    field_simp
    ring
  rw [← he]
  exact hd

theorem cumulant_tilt {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    iteratedDeriv (n+1) (psi p) = fun u => (κ (n+1)).eval (tilt p u) := by
  induction n with
  | zero =>
    funext u
    rw [iteratedDeriv_succ, iteratedDeriv_zero, (deriv_psi hp u).deriv]
    simp [κ]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have h := ((κ (n+1)).hasDerivAt (tilt p u)).comp u (deriv_tilt hp u)
    rw [Function.comp_def] at h
    rw [h.deriv]
    change _ = (κ (n+2)).eval (tilt p u)
    rw [κ, eval_mul, eval_mul, eval_sub, eval_one, eval_X, mul_comm]

theorem cumulant_at_zero {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    iteratedDeriv (n+1) (psi p) 0 = (κ (n+1)).eval p := by
  rw [cumulant_tilt hp]
  simp [tilt]

/-- A nonzero polynomial of degree at most n, with n distinct real roots in [0,1]. -/
structure FullRoots (P : ℝ[X]) (n : ℕ) : Prop where
  nonzero : P ≠ 0
  bound : P.natDegree ≤ n
  nodes : ∃ s : List ℝ, s.length = n ∧ List.Pairwise (· < ·) s ∧
    ∀ z ∈ s, z ∈ Icc (0:ℝ) 1 ∧ P.eval z = 0

theorem FullRoots.card {P : ℝ[X]} {n : ℕ} (h : FullRoots P n) :
    n ≤ P.roots.toFinset.card := by
  obtain ⟨s, hs, hsort, hz⟩ := h.nodes
  rw [← hs, ← List.toFinset_card_of_nodup hsort.nodup]
  apply Finset.card_le_card
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots h.nonzero).mpr
    (IsRoot.def.mpr (hz x (List.mem_toFinset.mp hx)).2))

theorem FullRoots.degree_eq {P : ℝ[X]} {n : ℕ} (h : FullRoots P n) :
    P.natDegree = n :=
  le_antisymm h.bound (h.card.trans (P.roots.toFinset_card_le.trans P.card_roots'))

theorem FullRoots.nodup {P : ℝ[X]} {n : ℕ} (h : FullRoots P n) :
    P.roots.Nodup :=
  Multiset.toFinset_card_eq_card_iff_nodup.mp
    (le_antisymm P.roots.toFinset_card_le ((P.card_roots'.trans h.bound).trans h.card))

theorem FullRoots.derivative_ne {P : ℝ[X]} {n : ℕ} (h : FullRoots P n) (hn : 0 < n) :
    P.derivative ≠ 0 := by
  intro he
  have hz := natDegree_eq_zero_of_derivative_eq_zero he
  exact hn.ne' (h.degree_eq.symm.trans hz)

theorem FullRoots.simple {P : ℝ[X]} {n : ℕ} (h : FullRoots P n) (hn : 0 < n)
    {x : ℝ} (hx : P.eval x = 0) : P.derivative.eval x ≠ 0 := by
  intro he
  have hpos := (rootMultiplicity_pos (h.derivative_ne hn)).mpr (IsRoot.def.mpr he)
  rw [derivative_rootMultiplicity_of_root (IsRoot.def.mpr hx)] at hpos
  have hone := Multiset.nodup_iff_count_le_one.mp h.nodup x
  rw [count_roots] at hone
  omega

private theorem quad_nonzero : (X * (1-X) : ℝ[X]) ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  intro h
  have he := sub_eq_zero.mp h
  have hdeg := congrArg natDegree he
  simp at hdeg

private theorem quad_bound : (X * (1-X) : ℝ[X]).natDegree ≤ 2 := by
  refine natDegree_mul_le.trans ?_
  have h : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  rw [natDegree_X]; omega

/-- k−1 interior derivative roots, augmented by the endpoints. -/
theorem FullRoots.step {P : ℝ[X]} {n : ℕ} (h : FullRoots P n) (hn : 0 < n) :
    FullRoots ((X * (1-X)) * P.derivative) (n+1) := by
  refine ⟨mul_ne_zero quad_nonzero (h.derivative_ne hn), ?_, ?_⟩
  · refine natDegree_mul_le.trans ((add_le_add quad_bound (natDegree_derivative_le P)).trans ?_)
    rw [h.degree_eq]
    omega
  · obtain ⟨s, hs, hsort, hz⟩ := h.nodes
    cases s with
    | nil => simp at hs; omega
    | cons x xs =>
      obtain ⟨t, ht, hto, htz⟩ := Calibration.Moments.rolle_step
        (f := fun z => P.eval z) (g := fun z => P.derivative.eval z)
        P.continuous.continuousOn (fun z _ => P.hasDerivAt z) hsort hz
      refine ⟨0 :: (t ++ [1]), ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hs
        simp only [List.length_cons, List.length_append, List.length_nil, ht]
        omega
      · apply List.pairwise_cons.mpr
        constructor
        · intro z hz'
          rcases List.mem_append.mp hz' with hm | hm
          · exact (htz z hm).2.1.1
          · simp at hm; simp [hm]
        · refine List.pairwise_append.mpr ⟨hto, by simp, ?_⟩
          intro z hz' y hy
          simp at hy; rw [hy]
          exact (htz z hz').2.1.2
      · intro z hz'
        rcases List.mem_cons.mp hz' with he | he
        · simp [he]
        · rcases List.mem_append.mp he with hm | hm
          · exact ⟨Ioo_subset_Icc_self (htz z hm).2.1, by simp [(htz z hm).2.2]⟩
          · simp at hm; simp [hm]

theorem all_roots (n : ℕ) : FullRoots (κ (n+2)) (n+2) := by
  induction n with
  | zero =>
    have h : κ 2 = X * (1-X) := by simp [κ]
    rw [h]
    exact ⟨quad_nonzero, quad_bound, [0,1], rfl, by simp, by
      intro z hz
      simp at hz
      rcases hz with h0 | h1
      · simp [h0]
      · simp [h1]⟩
  | succ n ih =>
    rw [κ]
    exact ih.step (by omega)

theorem consecutive_nonvanishing {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {k : ℕ} (hk : 2 ≤ k) : (κ k).eval p ≠ 0 ∨ (κ (k+1)).eval p ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  by_cases hz : (κ (n+2)).eval p = 0
  · right
    change (κ ((n+1)+2)).eval p ≠ 0
    rw [κ, eval_mul, eval_mul, eval_X, eval_sub, eval_one, eval_X]
    exact mul_ne_zero (mul_ne_zero hp.1.ne' (sub_pos.mpr hp.2).ne')
      ((all_roots n).simple (by omega) hz)
  · exact Or.inl hz

/-- Gaussian amplitude factor multiplied by the Bernoulli cumulant. -/
def A (k : ℕ) (p : ℝ) := ((2*k-1).doubleFactorial : ℝ) * (κ k).eval p

theorem A_ne {k : ℕ} {p : ℝ} (h : (κ k).eval p ≠ 0) : A k p ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne') h

theorem A_continuous (k : ℕ) : Continuous (A k) :=
  continuous_const.mul (κ k).continuous

/-- Order 2 is always available. For j ≥ 2 the pair is (2j−1,2j).
The value at index zero is used only for strict monotonicity. -/
def firstOrder (j : ℕ) := if j ≤ 1 then 2*j else 2*j-1

def chooseOrder (j : ℕ) (p : ℝ) : ℕ :=
  if |A (2*j) p| ≤ |A (firstOrder j) p| then firstOrder j else 2*j

theorem choice (j : ℕ) (p : ℝ) :
    chooseOrder j p = firstOrder j ∨ chooseOrder j p = 2*j := by
  unfold chooseOrder
  split <;> simp

theorem choice_one (p : ℝ) : chooseOrder 1 p = 2 := by
  simp [chooseOrder, firstOrder]

theorem choice_max (j : ℕ) (p : ℝ) :
    |A (chooseOrder j p) p| = max |A (firstOrder j) p| |A (2*j) p| := by
  unfold chooseOrder
  split
  · exact (max_eq_left (by assumption)).symm
  · rename_i h
    exact (max_eq_right (le_of_not_ge h)).symm

theorem choice_range (j : ℕ) (p : ℝ) :
    2*j-1 ≤ chooseOrder j p ∧ chooseOrder j p ≤ 2*j := by
  have h := choice j p
  unfold firstOrder at h
  split at h <;> omega

theorem choice_strictMono (p : ℝ) : StrictMono (fun j => chooseOrder j p) := by
  intro i j hij
  have hi := choice_range i p
  have hj := choice_range j p
  change chooseOrder i p < chooseOrder j p
  omega

theorem choice_bounds {j m : ℕ} (hj : 1 ≤ j) (hm : j ≤ m) (p : ℝ) :
    2 ≤ chooseOrder j p ∧ 2 * chooseOrder j p ≤ 4*m := by
  have h := choice_range j p
  by_cases hj' : j = 1
  · subst j
    rw [choice_one]
    omega
  · omega

theorem choice_nonzero {j : ℕ} (hj : 1 ≤ j) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    0 < |A (chooseOrder j p) p| := by
  by_cases hj' : j = 1
  · subst j
    rw [choice_one]
    apply abs_pos.mpr
    apply A_ne
    have h₂ : (κ 2).eval p = p * (1 - p) := by simp [κ]
    rw [h₂]
    exact mul_ne_zero hp.1.ne' (sub_pos.mpr hp.2).ne'
  rw [choice_max, firstOrder, if_neg (by omega : ¬j ≤ 1)]
  have h := consecutive_nonvanishing hp (k := 2*j-1) (by omega)
  rw [show 2*j-1+1 = 2*j by omega] at h
  rcases h with h | h
  · exact lt_of_lt_of_le (abs_pos.mpr (A_ne h)) (le_max_left _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr (A_ne h)) (le_max_right _ _)

theorem uniform_choice {P : Set ℝ} (hP : IsCompact P) (hne : P.Nonempty)
    (hp : P ⊆ Ioo (0:ℝ) 1) (m : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ p ∈ P, a ≤ |A (chooseOrder j p) p| := by
  induction m with
  | zero => exact ⟨1, zero_lt_one, fun j hj h => by omega⟩
  | succ n ih =>
    obtain ⟨a, ha, hmin⟩ := ih
    have hc : Continuous (fun p => |A (chooseOrder (n+1) p) p|) := by
      simp only [choice_max]
      exact (A_continuous _).abs.max (A_continuous _).abs
    obtain ⟨p, h, hle⟩ := hP.exists_isMinOn hne hc.continuousOn
    refine ⟨min a |A (chooseOrder (n+1) p) p|, lt_min ha
      (choice_nonzero (by omega) (hp h)), ?_⟩
    intro j hj hj' q hq
    by_cases he : j = n+1
    · subst j; exact (min_le_right _ _).trans (hle hq)
    · exact (min_le_left _ _).trans (hmin j hj (by omega) q hq)

private theorem A_lipschitz (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1,
      |A k q - A k p| ≤ L * |q-p| := by
  let R : ℝ[X] := C ((2*k-1).doubleFactorial : ℝ) * κ k
  have hR (x : ℝ) : R.eval x = A k x := by simp [R, A]
  obtain ⟨u, _, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0, by simp⟩) R.derivative.continuous.abs.continuousOn
  refine ⟨|R.derivative.eval u|, abs_nonneg _, ?_⟩
  intro p hp q hq
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => R.eval x) (f' := fun x => R.derivative.eval x)
    (C := |R.derivative.eval u|) (fun z _ => R.hasDerivWithinAt z _)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hm hz) (convex_Icc 0 1) hp hq
  simpa only [Real.norm_eq_abs, hR] using h

theorem uniform_lipschitz (M : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k ≤ M, ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1,
      |A k q - A k p| ≤ L * |q-p| := by
  induction M with
  | zero =>
    obtain ⟨L, hL, h⟩ := A_lipschitz 0
    exact ⟨L, hL, fun k hk => by rw [Nat.eq_zero_of_le_zero hk]; exact h⟩
  | succ M ih =>
    obtain ⟨L, hL, h⟩ := ih
    obtain ⟨L', _, h'⟩ := A_lipschitz (M+1)
    refine ⟨max L L', hL.trans (le_max_left _ _), ?_⟩
    intro k hk p hp q hq
    by_cases he : k = M+1
    · subst k
      exact (h' p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    · exact (h k (by omega) p hp q hq).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- The identity underlying Equation (eq:one-sided). -/
theorem perturbation_identity (a b u v : ℝ) :
    a * (u - v) = (a * u - b * v) + (b-a) * v := by ring

/-- Only the coefficient of the first law needs a lower bound. -/
theorem one_sided {a b u v a₀ B C L δ : ℝ} (ha : 0 < a₀) (ha' : a₀ ≤ |a|)
    (hb : |b-a| ≤ L * δ) (hv : |v| ≤ B) (hd : |a*u-b*v| ≤ C * δ) :
    |u-v| ≤ ((C + L * B) / a₀) * δ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  calc
    _ ≤ |u-v| * |a| := mul_le_mul_of_nonneg_left ha' (abs_nonneg _)
    _ = |(a*u-b*v)+(b-a)*v| := by rw [mul_comm, ← abs_mul, perturbation_identity]
    _ ≤ |a*u-b*v| + |(b-a)*v| := abs_add_le _ _
    _ ≤ C * δ + L * δ * B := by
      rw [abs_mul]
      exact add_le_add hd (mul_le_mul hb hv (abs_nonneg _) ((abs_nonneg _).trans hb))
    _ = _ := by ring

/-- Uniform selected-order bound. Inputs S and S' are the two directional
power-sum sequences, with the cumulant and activation discrepancies supplied
by the preceding moment and activation steps. No lower bound on A k q enters. -/
theorem selected_bound {P : Set ℝ} (hP : IsCompact P) (hne : P.Nonempty)
    (hp : P ⊆ Ioo (0:ℝ) 1) (m : ℕ) {B C D : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ p ∈ P, ∀ q ∈ P, ∀ δ : ℝ, ∀ S S' : ℕ → ℝ,
      |q-p| ≤ D * δ →
      (∀ k, 2 ≤ k → k ≤ 2*m → |S' k| ≤ B) →
      (∀ k, 2 ≤ k → k ≤ 2*m → |A k p * S k - A k q * S' k| ≤ C * δ) →
      ∀ j, 1 ≤ j → j ≤ m → |S (chooseOrder j p) - S' (chooseOrder j p)| ≤ E * δ := by
  obtain ⟨a, ha, hu⟩ := uniform_choice hP hne hp m
  obtain ⟨L, hL, hl⟩ := uniform_lipschitz (2*m)
  refine ⟨(C + (L*D) * B) / a, by positivity, ?_⟩
  intro p hpt q hqt δ S S' hpq hs hc j hj hm
  obtain ⟨h₁, h₂⟩ := choice_bounds hj hm p
  have hk : chooseOrder j p ≤ 2*m := by omega
  refine one_sided ha (hu j hj hm p hpt) ?_ (hs _ h₁ hk) (hc _ h₁ hk)
  refine (hl _ hk p (Ioo_subset_Icc_self (hp hpt)) q (Ioo_subset_Icc_self (hp hqt))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpq hL

end Calibration.Cumulants
