import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Moment matching and the Pearson bound (Section 5)

The factorization input below expresses that the two real root lists solve the
two polynomial equations. In particular, distinctness of the roots is unnecessary
for the identities. Analytic existence and displacement of real root branches
are separate questions.
-/

noncomputable section

namespace Calibration.Cancellation

section Roots

open Finset MvPolynomial

variable {m k : ℕ}

/-- Monic polynomial with the indicated real roots, counted with multiplicity. -/
def rootPoly (x : Fin m → ℝ) : Polynomial ℝ :=
  ∏ i, (Polynomial.X - Polynomial.C (x i))

/-- The coefficient of degree m - k in terms of the evaluated symmetric function. -/
theorem rootPoly_coeff (x : Fin m → ℝ) (hk : k ≤ m) :
    (rootPoly x).coeff (m - k) =
      (-1 : ℝ) ^ k * aeval x (esymm (Fin m) ℝ k) := by
  rw [aeval_esymm_eq_multiset_esymm]
  let roots := (univ : Finset (Fin m)).val.map x
  have hcard : roots.card = m := by simp [roots]
  have hcoeff := Multiset.prod_X_sub_C_coeff roots
    (show m - k ≤ roots.card by rw [hcard]; exact Nat.sub_le _ _)
  rw [hcard, Nat.sub_sub_self hk] at hcoeff
  simpa only [rootPoly, Finset.prod_eq_multiset_prod, roots, Multiset.map_map,
    Function.comp_def] using hcoeff

/-- Changing the constant coefficient leaves all elementary symmetric functions
of index strictly less than m unchanged. -/
theorem esymm_match {x y : Fin m → ℝ} {η : ℝ}
    (shift : rootPoly y = rootPoly x + Polynomial.C η) (hk : k < m) :
    aeval x (esymm (Fin m) ℝ k) = aeval y (esymm (Fin m) ℝ k) := by
  apply mul_left_cancel₀ (pow_ne_zero k (show (-1 : ℝ) ≠ 0 by norm_num))
  rw [← rootPoly_coeff x hk.le, ← rootPoly_coeff y hk.le, shift, Polynomial.coeff_add]
  simp [Polynomial.coeff_C, Nat.sub_ne_zero_of_lt hk]

/-- Newton's recurrence on the two lists, with induction over the degree. -/
theorem psum_match {x y : Fin m → ℝ} {η : ℝ}
    (shift : rootPoly y = rootPoly x + Polynomial.C η) (hk : k < m) :
    aeval x (psum (Fin m) ℝ k) = aeval y (psum (Fin m) ℝ k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · simp [hz]
    rw [psum_eq_mul_esymm_sub_sum (Fin m) ℝ k (Nat.pos_of_ne_zero hz)]
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
      esymm_match shift hk]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hadd, hmem⟩ := Finset.mem_filter.mp ha
    have heq := Finset.mem_antidiagonal.mp hadd
    obtain ⟨hpos, hlt⟩ := Set.mem_Ioo.mp hmem
    have hlt' : a.2 < k := by omega
    rw [esymm_match shift (hlt.trans hk), ih a.2 hlt' (hlt'.trans hk)]

/-- Equation eq:match. This also includes the common zeroth power sum. -/
theorem power_sum_match {x y : Fin m → ℝ} {η : ℝ}
    (shift : rootPoly y = rootPoly x + Polynomial.C η) (hk : k < m) :
    ∑ i, x i ^ k = ∑ i, y i ^ k := by
  simpa only [psum, map_sum, map_pow, aeval_X] using psum_match shift hk

end Roots

section Characteristic

variable {m k : ℕ}

/-- Angular contribution to log characteristic function at one frequency.
Here a and b are the first two frequency coordinates. -/
def angularLog (p g a b z : ℝ) : ℝ :=
  Real.log (1 - p + p * Real.exp ((-(g ^ 2) / 2) *
    (a * Real.cos z + b * Real.sin z) ^ 2))

/-- No singularities occur in the Bernoulli–Gaussian angular logarithm. -/
theorem angularLog_smooth {p : ℝ} (hp : 0 < p) (hp' : p < 1) (g a b : ℝ) (k : ℕ) :
    ContDiff ℝ k (angularLog p g a b) := by
  unfold angularLog
  refine ContDiff.log ?_ ?_
  · exact contDiff_const.add (contDiff_const.mul
      (contDiff_const.mul (((contDiff_const.mul contDiff_id.cos).add
        (contDiff_const.mul contDiff_id.sin)).pow 2)).exp)
  · intro z
    exact (add_pos (sub_pos.mpr hp') (mul_pos hp (Real.exp_pos _))).ne'

/-- Differentiating a finite sum of rescaled functions at the collision. -/
theorem scaled_sum_deriv (x : Fin m → ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ k F) :
    iteratedDeriv k (fun s => ∑ i, F (x i * s)) 0 =
      (∑ i, x i ^ k) * iteratedDeriv k F 0 := by
  have h : ∀ i ∈ Finset.univ, ContDiff ℝ k (fun s => F (x i * s)) :=
    fun i _ => hF.comp (contDiff_const.mul contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_sum h, Finset.sum_apply,
    ContinuousMultilinearMap.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change iteratedDeriv k (fun s => F (x i * s)) 0 = x i ^ k * iteratedDeriv k F 0
  rw [iteratedDeriv_comp_const_mul hF]
  simp

/-- The noise term c is fixed across the two angular dictionaries. -/
def logPath (x : Fin m → ℝ) (F : ℝ → ℝ) (c s : ℝ) : ℝ :=
  c + ∑ i, F (x i * s)

/-- The order-k derivatives of the log characteristic functions agree below m. -/
theorem logPath_match {x y : Fin m → ℝ} {η : ℝ}
    (shift : rootPoly y = rootPoly x + Polynomial.C η) (hk : k < m)
    {F : ℝ → ℝ} (hF : ContDiff ℝ k F) (c : ℝ) :
    iteratedDeriv k (logPath x F c) 0 = iteratedDeriv k (logPath y F c) 0 := by
  by_cases hz : k = 0
  · simp [hz, logPath]
  unfold logPath
  rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hz),
    iteratedDeriv_const_add (Nat.pos_of_ne_zero hz),
    scaled_sum_deriv x hF, scaled_sum_deriv y hF, power_sum_match shift hk]

/-- Equation eq:logcf after exponentiation. The equality holds at every
frequency, for any common Gaussian log noise term c. -/
theorem characteristic_match {x y : Fin m → ℝ} {η p : ℝ}
    (shift : rootPoly y = rootPoly x + Polynomial.C η) (hk : k < m)
    (hp : 0 < p) (hp' : p < 1) (g a b c : ℝ) :
    iteratedDeriv k (Real.exp ∘ logPath x (angularLog p g a b) c) 0 =
      iteratedDeriv k (Real.exp ∘ logPath y (angularLog p g a b) c) 0 := by
  let F := angularLog p g a b
  have hF : ∀ n : ℕ, ContDiff ℝ n F := angularLog_smooth hp hp' g a b
  have smooth (z : Fin m → ℝ) : ContDiff ℝ k (logPath z F c) :=
    contDiff_const.add (ContDiff.sum fun i _ => (hF k).comp (contDiff_const.mul contDiff_id))
  have atZero : logPath x F c 0 = logPath y F c 0 := by simp [logPath]
  change iteratedDeriv k (Real.exp ∘ logPath x F c) 0 =
    iteratedDeriv k (Real.exp ∘ logPath y F c) 0
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition Real.contDiff_exp.contDiffAt
        (smooth x).contDiffAt le_rfl,
      iteratedDeriv_comp_eq_sum_orderedFinpartition Real.contDiff_exp.contDiffAt
        (smooth y).contDiffAt le_rfl]
  apply Finset.sum_congr rfl
  intro d _
  rw [atZero]
  refine congrArg (fun u : ℝ => iteratedDeriv d.length Real.exp (logPath y F c 0) * u) ?_
  apply Finset.prod_congr rfl
  intro j _
  exact logPath_match (k := d.partSize j) shift ((d.partSize_le j).trans_lt hk) (hF (d.partSize j)) c

end Characteristic

section Mixed

open Set

/-- The scale argument s is nonnegative. The perturbation η may have either
sign. Here n+1 is the source count. The hypotheses concern the mixed
derivative of the whitened density evaluated at a single spatial point. -/
theorem mixed_taylor_bound {n : ℕ} {s η A : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (f : ℝ → ℝ → ℝ) (d : ℝ → ℝ → ℝ)
    (hη : ∀ u ∈ uIcc 0 η, HasDerivAt (f s) (d u s) u)
    (hsmooth : ∀ u ∈ uIcc 0 η, ContDiffOn ℝ (n + 1) (d u) (Icc 0 s))
    (hvanish : ∀ u ∈ uIcc 0 η, ∀ j : ℕ, j < n + 1 →
      iteratedDerivWithin j (d u) (Icc 0 s) 0 = 0)
    (hbound : ∀ u ∈ uIcc 0 η, ∀ v ∈ Icc 0 s,
      ‖iteratedDerivWithin (n + 1) (d u) (Icc 0 s) v‖ ≤ A) :
    |f s η - f s 0| ≤ A * |η| * s ^ (n + 1) := by
  have hd : ∀ u ∈ uIcc 0 η, ‖deriv (f s) u‖ ≤ A * s ^ (n + 1) := by
    intro u hu
    have ht := taylor_mean_remainder_bound (n := n) hs (hsmooth u hu)
      (right_mem_Icc.mpr hs) (hbound u hu)
    have hz : taylorWithinEval (d u) n (Icc 0 s) 0 s = 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hvanish u hu j (Finset.mem_range.mp hj), smul_zero]
    rw [(hη u hu).deriv]
    rw [hz, sub_zero, sub_zero] at ht
    exact ht.trans (div_le_self (by positivity)
      (show 1 ≤ (n.factorial : ℝ) by exact_mod_cast Nat.factorial_pos n))
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hη u hu).differentiableAt) hd (convex_uIcc _ _)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end Mixed

section Pearson

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Absorb a polynomial into half of the Gaussian exponent, with an
explicit constant that depends only on the degree. -/
theorem gaussian_tail_domination (r : ℝ) (p : ℕ) :
    (1 + r ^ p) ^ 2 * Real.exp (-2 * r ^ 2 / 15) ≤
      (2 * (1 + 15 ^ p * p.factorial)) * Real.exp (-(1 / 15) * r ^ 2) := by
  have hr : 0 ≤ r ^ 2 / 15 := by positivity
  have he := Real.pow_div_factorial_le_exp _ hr p
  have hpos : 0 < (p.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hpos, div_pow, div_le_iff₀ (by positivity), ← pow_mul, mul_comm 2 p,
    pow_mul] at he
  have hpoly : (1 + r ^ p) ^ 2 ≤
      (2 * (1 + 15 ^ p * p.factorial)) * Real.exp (r ^ 2 / 15) := by
    linarith only [sq_nonneg (1 - r ^ p), he, Real.one_le_exp hr]
  refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- Integrability of the actual majorant in eq:chi on any finite-dimensional
Euclidean space, with Lebesgue measure. -/
theorem gaussian_tail_integrable (p : ℕ) :
    Integrable (fun z : V => (1 + ‖z‖ ^ p) ^ 2 * Real.exp (-2 * ‖z‖ ^ 2 / 15)) := by
  have hg : Integrable (fun z : V => Real.exp (-(1 / 15) * ‖z‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (↑(1 / 15 : ℝ) : ℂ)) (by norm_num) 0 (0 : V)).norm
    simpa only [zero_mul, add_zero, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal] using h
  refine (hg.const_mul (2 * (1 + 15 ^ p * p.factorial))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact gaussian_tail_domination ‖z‖ p

/-- The two Gaussian exponents combine to give a fixed, strictly negative
quadratic exponent in the Pearson integrand. -/
theorem pearson_pointwise {x y A B η s r : ℝ} {m p : ℕ} (hB : 0 < B)
    (hfloor : B * Real.exp (-2 * r ^ 2 / 3) ≤ y)
    (hgap : |x - y| ≤ A * (1 + r ^ p) * Real.exp (-2 * r ^ 2 / 5) * |η| * s ^ m) :
    (x - y) ^ 2 / y ≤ (A ^ 2 / B * η ^ 2 * s ^ (2 * m)) *
      ((1 + r ^ p) ^ 2 * Real.exp (-2 * r ^ 2 / 15)) := by
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hfloor
  rw [div_le_iff₀ hy]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hgap 2
  rw [sq_abs] at hsq
  refine hsq.trans ?_
  have hs : 0 ≤ s ^ (2 * m) := by rw [mul_comm 2 m, pow_mul]; exact sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hfloor (by positivity))
  have hexp : Real.exp (-2 * r ^ 2 / 5) ^ 2 =
      Real.exp (-2 * r ^ 2 / 15) * Real.exp (-2 * r ^ 2 / 3) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [mul_pow, mul_pow, mul_pow, hexp, sq_abs, mul_comm 2 m, pow_mul]
  apply le_of_eq
  field_simp
  ring

/-- From a lower density envelope and a pointwise density difference bound
obtain both integrability and the uniform two-parameter divergence bound.
The prefactor is independent of s and η when A, B, p and V are fixed. -/
theorem pearson_bound {f g : V → ℝ} {A B η s : ℝ} {m p : ℕ} (hB : 0 < B)
    (hf : Measurable f) (hg : Measurable g)
    (hfloor : ∀ z, B * Real.exp (-2 * ‖z‖ ^ 2 / 3) ≤ g z)
    (hgap : ∀ z, |f z - g z| ≤
      A * (1 + ‖z‖ ^ p) * Real.exp (-2 * ‖z‖ ^ 2 / 5) * |η| * s ^ m) :
    Integrable (fun z => (f z - g z) ^ 2 / g z) ∧
    (∫ z, (f z - g z) ^ 2 / g z) ≤
      (A ^ 2 / B * (∫ z : V, (1 + ‖z‖ ^ p) ^ 2 * Real.exp (-2 * ‖z‖ ^ 2 / 15))) *
        η ^ 2 * s ^ (2 * m) := by
  have major := (gaussian_tail_integrable (V := V) p).const_mul
    (A ^ 2 / B * η ^ 2 * s ^ (2 * m))
  have pointwise := fun z => pearson_pointwise hB (hfloor z) (hgap z)
  have integr : Integrable (fun z => (f z - g z) ^ 2 / g z) := by
    refine major.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun z => ?_)
    have hgpos : 0 < g z := lt_of_lt_of_le (by positivity) (hfloor z)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pointwise z
  refine ⟨integr, (integral_mono integr major pointwise).trans_eq ?_⟩
  rw [integral_const_mul]
  ring

end Pearson

section Transfer

open Set MeasureTheory Filter
open scoped Topology

variable {V : Type*} {n : ℕ}

/-- Evaluation of the k-th scale derivative at the collision for each frequency.
The maps a,b express the first two frequency coordinates, while c includes
the common Gaussian noise term. -/
def frequencyDerivative (x : Fin (n+1) → ℝ) (p g : ℝ) (a b c : V → ℝ) (k : ℕ)
    (t : V) : ℝ :=
  iteratedDeriv k (Real.exp ∘ logPath x (angularLog p g (a t) (b t)) (c t)) 0

/-- Any fixed inversion operator T transfers the frequency identities.
For the manuscript T is inverse Fourier transformation in common whitened
coordinates. Differentiation through the transform and commutation of mixed
derivatives are explicit hypotheses. -/
theorem mixed_vanishing {s u p g : ℝ} {U : Set ℝ} (hU : IsOpen U) (hu : u ∈ U)
    (a b c : V → ℝ) (x : ℝ → Fin (n+1) → ℝ)
    (hp : 0 < p) (hp' : p < 1)
    (hroot : ∀ w ∈ U, rootPoly (x w) = rootPoly (x 0) + Polynomial.C w)
    (T : (V → ℝ) → ℝ) (f : ℝ → ℝ → ℝ) {k : ℕ} (hk : k < n+1)
    (htransfer : ∀ w ∈ U, iteratedDerivWithin k (fun r => f r w) (Icc 0 s) 0 =
      T (frequencyDerivative (x w) p g a b c k))
    (hcommute : iteratedDerivWithin k (fun r => deriv (f r) u) (Icc 0 s) 0 =
      deriv (fun w => iteratedDerivWithin k (fun r => f r w) (Icc 0 s) 0) u) :
    iteratedDerivWithin k (fun r => deriv (f r) u) (Icc 0 s) 0 = 0 := by
  have heq : (fun w => iteratedDerivWithin k (fun r => f r w) (Icc 0 s) 0) =ᶠ[𝓝 u]
      (fun _ => T (frequencyDerivative (x 0) p g a b c k)) := by
    filter_upwards [hU.mem_nhds hu] with w hw
    rw [htransfer w hw]
    apply congrArg T
    funext t
    exact (characteristic_match (hroot w hw) hk hp hp' g (a t) (b t) (c t)).symm
  rw [hcommute, heq.deriv_eq, deriv_const]

/-- The two orientations of the Pearson divergence use the same envelope. -/
def PearsonAtMost [MeasureSpace V] (f g : V → ℝ) (L : ℝ) : Prop :=
  Integrable (fun z => (f z - g z) ^ 2 / g z) ∧
  (∫ z, (f z - g z) ^ 2 / g z) ≤ L

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The prefactor only depends on the Euclidean space, the degree and
the constants in the two derivative and density envelopes. -/
def pearsonConstant (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (A B : ℝ) (d : ℕ) : ℝ :=
  A ^ 2 / B * (∫ z : V, (1 + ‖z‖ ^ d) ^ 2 * Real.exp (-2 * ‖z‖ ^ 2 / 15))

/-- Conditional form of eq:chi in both directions for the source count m = n+1.
The degree d can be chosen as 2m+2. The remaining model-specific inputs are
real root branches on an open perturbation interval, a common inversion
formula for differentiated densities, smoothness and mixed derivative
commutation, and the two pointwise envelopes obtained by whitening.
No input bound on the density difference or on either divergence is used. -/
theorem pearson_from_angular {s η p g A B : ℝ} {U : Set ℝ} {d : ℕ}
    (hs : 0 ≤ s) (hU : IsOpen U) (hseg : uIcc 0 η ⊆ U)
    (hp : 0 < p) (hp' : p < 1) (hA : 0 ≤ A) (hB : 0 < B)
    (a b c : V → ℝ) (x : ℝ → Fin (n+1) → ℝ)
    (hroot : ∀ w ∈ U, rootPoly (x w) = rootPoly (x 0) + Polynomial.C w)
    (T : V → (V → ℝ) → ℝ) (f : ℝ → ℝ → V → ℝ)
    (hmeas : ∀ w ∈ U, Measurable (f s w))
    (hdiff : ∀ z u, u ∈ U → DifferentiableAt ℝ (fun w => f s w z) u)
    (hsmooth : ∀ z u, u ∈ U →
      ContDiffOn ℝ (n + 1) (fun r => deriv (fun w => f r w z) u) (Icc 0 s))
    (htransfer : ∀ z w, w ∈ U → ∀ k : ℕ, k < n+1 →
      iteratedDerivWithin k (fun r => f r w z) (Icc 0 s) 0 =
        T z (frequencyDerivative (x w) p g a b c k))
    (hcommute : ∀ z u, u ∈ U → ∀ k : ℕ, k < n+1 →
      iteratedDerivWithin k (fun r => deriv (fun w => f r w z) u) (Icc 0 s) 0 =
        deriv (fun w => iteratedDerivWithin k (fun r => f r w z) (Icc 0 s) 0) u)
    (henvelope : ∀ z u, u ∈ U → ∀ v ∈ Icc 0 s,
      ‖iteratedDerivWithin (n+1) (fun r => deriv (fun w => f r w z) u) (Icc 0 s) v‖ ≤
        A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5))
    (hfloor : ∀ w ∈ U, ∀ z, B * Real.exp (-2 * ‖z‖ ^ 2 / 3) ≤ f s w z) :
    PearsonAtMost (f s 0) (f s η) (pearsonConstant V A B d * η ^ 2 * s ^ (2 * (n+1))) ∧
    PearsonAtMost (f s η) (f s 0) (pearsonConstant V A B d * η ^ 2 * s ^ (2 * (n+1))) := by
  have hgap (z : V) : |f s η z - f s 0 z| ≤
      A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5) * |η| * s ^ (n+1) := by
    refine mixed_taylor_bound hs (by positivity) (fun r w => f r w z)
      (fun u r => deriv (fun w => f r w z) u)
      (fun u hu => (hdiff z u (hseg hu)).hasDerivAt)
      (fun u hu => hsmooth z u (hseg hu)) ?_ (fun u hu => henvelope z u (hseg hu))
    intro u hu k hk
    exact mixed_vanishing hU (hseg hu) a b c x hp hp' hroot (T z)
      (fun r w => f r w z) hk (fun w hw => htransfer z w hw k hk)
      (hcommute z u (hseg hu) k hk)
  have h0 := hseg left_mem_uIcc
  have hη := hseg right_mem_uIcc
  constructor
  · exact pearson_bound hB (hmeas 0 h0) (hmeas η hη) (hfloor η hη)
      (fun z => (abs_sub_comm _ _).le.trans (hgap z))
  · exact pearson_bound hB (hmeas η hη) (hmeas 0 h0) (hfloor 0 h0) hgap

end Transfer

section FixedPerturbation

open Set MeasureTheory Filter
open scoped Topology

variable {m : ℕ} {S : ℝ}

/-- Pointwise Taylor limit with lower derivatives zero at the left endpoint. -/
theorem normalized_difference_tendsto {D : ℝ → ℝ} (hS : 0 < S)
    (hsmooth : ContDiffOn ℝ m D (Icc 0 S))
    (hzero : ∀ k : ℕ, k < m → iteratedDerivWithin k D (Icc 0 S) 0 = 0) :
    Tendsto (fun s => D s / s ^ m) (𝓝[>] (0 : ℝ))
      (𝓝 (iteratedDerivWithin m D (Icc 0 S) 0 / m.factorial)) := by
  have h := Real.taylor_tendsto (convex_Icc _ _) (left_mem_Icc.mpr hS.le) hsmooth
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 S] (0 : ℝ) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hS]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  let c := iteratedDerivWithin m D (Icc 0 S) 0 / m.factorial
  have hlim := (h.mono_left hle).add (tendsto_const_nhds (x := c))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  dsimp only [c]
  rw [taylor_within_apply, Finset.sum_range_succ]
  have hz : ∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹ * (s - 0) ^ k) •
      iteratedDerivWithin k D (Icc 0 S) 0 = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hzero k (Finset.mem_range.mp hk), smul_zero]
  rw [hz, zero_add, sub_zero, smul_eq_mul]
  field_simp
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Dominated convergence for a fixed path. The same numerator D² is used
for both orientations, so either density can play the role of G. -/
theorem normalized_pearson_tendsto {A B : ℝ} {d : ℕ}
    (hS : 0 < S) (hB : 0 < B) (D G : ℝ → V → ℝ) (R : V → ℝ)
    (hmeas : ∀ s ∈ Ioc 0 S, Measurable (D s) ∧ Measurable (G s))
    (hsmooth : ∀ z, ContDiffOn ℝ m (fun s => D s z) (Icc 0 S))
    (hzero : ∀ z k, k < m → iteratedDerivWithin k (fun s => D s z) (Icc 0 S) 0 = 0)
    (hgap : ∀ s ∈ Ioc 0 S, ∀ z, |D s z| ≤
      A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5) * s ^ m)
    (hfloor : ∀ s ∈ Ioc 0 S, ∀ z, B * Real.exp (-2 * ‖z‖ ^ 2 / 3) ≤ G s z)
    (hpos : ∀ z, 0 < R z)
    (hcollapse : ∀ z, Tendsto (fun s => G s z) (𝓝[>] (0 : ℝ)) (𝓝 (R z))) :
    Tendsto (fun s => (∫ z, D s z ^ 2 / G s z) / s ^ (2 * m)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, (iteratedDerivWithin m (fun s => D s z) (Icc 0 S) 0 /
        m.factorial) ^ 2 / R z)) := by
  let H : ℝ → V → ℝ := fun s z => (D s z / s ^ m) ^ 2 / G s z
  have heq (s : ℝ) : (∫ z, D s z ^ 2 / G s z) / s ^ (2 * m) = ∫ z, H s z := by
    rw [← integral_div]
    congr 1
    funext z
    dsimp [H]
    rw [div_pow, div_right_comm, ← pow_mul, mul_comm m 2]
  simp_rw [heq]
  have hmaj := (gaussian_tail_integrable (V := V) d).const_mul (A ^ 2 / B)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hmaj ?_
  · filter_upwards [Ioc_mem_nhdsGT hS] with s hs
    have ⟨hmeasD, hmeasG⟩ := hmeas s hs
    exact Measurable.aestronglyMeasurable (by unfold H; fun_prop)
  · filter_upwards [Ioc_mem_nhdsGT hS] with s hs
    refine ae_of_all _ fun z => ?_
    have hgpos : 0 < G s z := lt_of_lt_of_le (by positivity) (hfloor s hs z)
    have hspos : 0 < s := hs.1
    have hscaled : |(D s z / s ^ m + G s z) - G s z| ≤
        A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5) * |(1 : ℝ)| * 1 ^ m := by
      rw [add_sub_cancel_right, abs_div, abs_of_pos (pow_pos hspos m), abs_one, one_pow,
        mul_one, mul_one]
      exact (div_le_iff₀ (pow_pos hspos m)).mpr (hgap s hs z)
    have h := pearson_pointwise hB (hfloor s hs z) hscaled
    simp only [add_sub_cancel_right, one_pow, mul_one] at h
    dsimp [H]
    rw [abs_of_nonneg (by positivity)]
    exact h
  · refine ae_of_all _ fun z => ?_
    exact ((normalized_difference_tendsto hS (hsmooth z) (hzero z)).pow 2).div
      (hcollapse z) (hpos z).ne'

/-- Cauchy–Schwarz for one bounded feature, expressed without square roots.
Use the nonnegativity of a square and the unit mass of the denominator. -/
theorem bounded_feature_sq_le_pearson {D G φ : V → ℝ}
    (hG : ∀ z, 0 < G z) (hGint : Integrable G) (hnorm : ∫ z, G z = 1)
    (hφ : ∀ z, |φ z| ≤ 1) (hfeat : Integrable (fun z => D z * φ z))
    (hchi : Integrable (fun z => D z ^ 2 / G z)) :
    (∫ z, D z * φ z) ^ 2 ≤ ∫ z, D z ^ 2 / G z := by
  let a := ∫ z, D z * φ z
  have point (z : V) :
      (2 * a) * (D z * φ z) ≤ D z ^ 2 / G z + a ^ 2 * G z := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (hG z)]
    have hφsq : φ z ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hφ z) 2
    linarith only [sq_nonneg (D z - a * G z * φ z),
      mul_nonneg (sq_nonneg (a * G z)) (sub_nonneg.mpr hφsq)]
  have h := integral_mono (hfeat.const_mul (2 * a))
    (hchi.add (hGint.const_mul (a ^ 2))) point
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hchi (hGint.const_mul _), integral_const_mul,
    hnorm] at h
  dsimp [a] at h
  linarith only [h]

/-- The fixed-perturbation pointwise density bound needed in dominated
convergence. Unlike the two-parameter theorem, this takes derivatives of the
density difference in the scale alone. -/
theorem fixed_taylor_bound {D : ℝ → ℝ} {A s : ℝ}
    (hS : 0 < S) (hs : s ∈ Ioc 0 S) (hA : 0 ≤ A)
    (hsmooth : ContDiffOn ℝ (m + 1) D (Icc 0 S))
    (hzero : ∀ k : ℕ, k < m + 1 → iteratedDerivWithin k D (Icc 0 S) 0 = 0)
    (hbound : ∀ v ∈ Icc 0 S, ‖iteratedDerivWithin (m + 1) D (Icc 0 S) v‖ ≤ A) :
    |D s| ≤ A * s ^ (m + 1) := by
  have ht := taylor_mean_remainder_bound (n := m) hS.le hsmooth
    (Ioc_subset_Icc_self hs) hbound
  have hz : taylorWithinEval D m (Icc 0 S) 0 s = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hzero j (Finset.mem_range.mp hj), smul_zero]
  rw [hz, sub_zero, sub_zero, Real.norm_eq_abs] at ht
  have hs' := hs.1
  exact ht.trans (div_le_self (by positivity)
    (show 1 ≤ (m.factorial : ℝ) by exact_mod_cast Nat.factorial_pos m))

/-- Common positive normalized limit in cor:sharpchi. The lower comparison
is required only along one feature at each small scale. The proof derives
the order bound for the density difference by Taylor's theorem and uses
dominated convergence in both directions. -/
theorem fixed_pearson_limit {A B c : ℝ} {d : ℕ} (hS : 0 < S) (hA : 0 ≤ A)
    (hB : 0 < B) (hc : 0 < c) (F G : ℝ → V → ℝ) (R : V → ℝ)
    (hmeas : ∀ s ∈ Ioc 0 S, Measurable (F s) ∧ Measurable (G s))
    (hnorm : ∀ s ∈ Ioc 0 S, Integrable (G s) ∧ (∫ z, G s z) = 1)
    (hsmooth : ∀ z, ContDiffOn ℝ (m + 1) (fun s => F s z - G s z) (Icc 0 S))
    (hzero : ∀ z k, k < m + 1 →
      iteratedDerivWithin k (fun s => F s z - G s z) (Icc 0 S) 0 = 0)
    (hbound : ∀ z v, v ∈ Icc 0 S →
      ‖iteratedDerivWithin (m + 1) (fun s => F s z - G s z) (Icc 0 S) v‖ ≤
        A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5))
    (hfloor : ∀ s ∈ Ioc 0 S, ∀ z,
      B * Real.exp (-2 * ‖z‖ ^ 2 / 3) ≤ min (F s z) (G s z))
    (hpos : ∀ z, 0 < R z)
    (hcollapse : ∀ z, Tendsto (fun s => F s z) (𝓝[>] (0 : ℝ)) (𝓝 (R z)) ∧
      Tendsto (fun s => G s z) (𝓝[>] (0 : ℝ)) (𝓝 (R z)))
    (hfeature : ∀ s ∈ Ioc 0 S, ∃ φ : V → ℝ, (∀ z, |φ z| ≤ 1) ∧
      Integrable (fun z => (F s z - G s z) * φ z) ∧
      c * s ^ (m + 1) ≤ |∫ z, (F s z - G s z) * φ z|) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun s => (∫ z, (F s z - G s z) ^ 2 / G s z) / s ^ (2 * (m + 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 L) ∧
      Tendsto (fun s => (∫ z, (G s z - F s z) ^ 2 / F s z) / s ^ (2 * (m + 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let D := fun s z => F s z - G s z
  have gap (s : ℝ) (hs : s ∈ Ioc 0 S) (z : V) :
      |D s z| ≤ A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5) * s ^ (m + 1) :=
    fixed_taylor_bound hS hs (by positivity) (hsmooth z) (hzero z) (hbound z)
  have hD (s : ℝ) (hs : s ∈ Ioc 0 S) : Measurable (D s) :=
    (hmeas s hs).1.sub (hmeas s hs).2
  have hg s hs z := (le_min_iff.mp (hfloor s hs z)).2
  have hf s hs z := (le_min_iff.mp (hfloor s hs z)).1
  have hn : ∀ z, ContDiffOn ℝ (↑(m + 1 : ℕ)) (fun s => D s z) (Icc 0 S) :=
    fun z => by simpa only [Nat.cast_add, Nat.cast_one, D] using hsmooth z
  have forward := normalized_pearson_tendsto (m := m+1) hS hB D G R
    (fun s hs => ⟨hD s hs, (hmeas s hs).2⟩) hn hzero gap hg hpos (fun z => (hcollapse z).2)
  have reverse := normalized_pearson_tendsto (m := m+1) hS hB D F R
    (fun s hs => ⟨hD s hs, (hmeas s hs).1⟩) hn hzero gap hf hpos (fun z => (hcollapse z).1)
  refine ⟨_, ?_, forward, ?_⟩
  · apply lt_of_lt_of_le (sq_pos_of_pos hc)
    apply ge_of_tendsto forward
    filter_upwards [Ioc_mem_nhdsGT hS] with s hs
    obtain ⟨φ, hφ, hφint, hφlow⟩ := hfeature s hs
    have hs' := hs.1
    have hi := (pearson_bound (η := 1) (s := s) (m := m+1) (A := A) (p := d)
      hB (hmeas s hs).1 (hmeas s hs).2 (hg s hs)
      (fun z => by simpa only [abs_one, mul_one] using gap s hs z)).1
    have lower := bounded_feature_sq_le_pearson (D := D s) (G := G s)
      (fun z => lt_of_lt_of_le (by positivity) (hg s hs z))
      (hnorm s hs).1 (hnorm s hs).2 hφ hφint hi
    rw [le_div_iff₀ (by positivity), mul_comm 2 (m+1), pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hφlow 2).trans ((sq_abs _).le.trans lower)
  · simp_rw [sub_sq_comm (G _ _) (F _ _)]
    exact reverse

end FixedPerturbation

section Inversion

open Set MeasureTheory Filter Metric
open scoped Topology

variable {V : Type*} [MeasureSpace V]

/-- Repeated differentiation under a fixed real inversion kernel. The
zeroth-order inversion identity is sufficient given measurable derivatives
bounded in a neighborhood by integrable functions. The interval starts at
zero, so the conclusion uses one-sided iterated derivatives there. -/
theorem differentiated_inversion {m : ℕ} {S : ℝ} (hS : 0 < S)
    (W : V → ℝ) (Φ : V → ℝ → ℝ) (f : ℝ → ℝ)
    {J : Set ℝ} (hopen : IsOpen J) (hsub : Icc 0 S ⊆ J)
    (hinv : ∀ r ∈ Icc 0 S, f r = ∫ t, W t * Φ t r)
    (hsmooth : ∀ t, ContDiff ℝ m (Φ t))
    (hmeas : ∀ j ≤ m, ∀ r ∈ J,
      AEStronglyMeasurable (fun t => W t * iteratedDeriv j (Φ t) r) volume)
    (henv : ∀ j ≤ m, ∃ bound : V → ℝ, Integrable bound ∧
      ∀ t r, r ∈ J → ‖W t * iteratedDeriv j (Φ t) r‖ ≤ bound t)
    {k : ℕ} (hk : k ≤ m) :
    ∀ r ∈ Icc 0 S, iteratedDerivWithin k f (Icc 0 S) r =
      ∫ t, W t * iteratedDeriv k (Φ t) r := by
  induction k with
  | zero =>
    intro r hr
    simpa only [iteratedDerivWithin_zero, iteratedDeriv_zero] using hinv r hr
  | succ k ih =>
    intro r hr
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hEq : EqOn (iteratedDerivWithin k f (Icc 0 S))
        (fun x => ∫ t, W t * iteratedDeriv k (Φ t) x) (Icc 0 S) :=
      fun _ hx => ih hk' _ hx
    rw [iteratedDerivWithin_succ, derivWithin_congr hEq (hEq hr)]
    have hJ := hopen.mem_nhds (hsub hr)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hJ
    obtain ⟨base, hbInt, hb⟩ := henv k hk'
    obtain ⟨bound, hInt, he⟩ := henv (k+1) hk
    have hder (t : V) (u : ℝ) :
        HasDerivAt (fun x => W t * iteratedDeriv k (Φ t) x)
          (W t * iteratedDeriv (k+1) (Φ t) u) u := by
      rw [iteratedDeriv_succ]
      exact ((hsmooth t).differentiable_iteratedDeriv k
        (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk)) u).hasDerivAt.const_mul (W t)
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x t => W t * iteratedDeriv k (Φ t) x)
      (F' := fun x t => W t * iteratedDeriv (k+1) (Φ t) x)
      (x₀ := r) (μ := volume) (bound := bound) hε
      (eventually_of_mem hJ (fun x hx => hmeas k hk' x hx))
      (hbInt.mono' (hmeas k hk' r (hsub hr)) (ae_of_all _ fun t => hb t r (hsub hr)))
      (hmeas (k+1) hk r (hsub hr))
      (ae_of_all _ fun t x hx => he t x (hball hx)) hInt
      (ae_of_all _ fun t x _ => hder t x)
    exact h.2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hS r hr)

/-- The angular BG characteristic function at arbitrary scale. -/
def angularCF {m : ℕ} (x : Fin m → ℝ) (p g : ℝ) (a b c : V → ℝ) (t : V) : ℝ → ℝ :=
  Real.exp ∘ logPath x (angularLog p g (a t) (b t)) (c t)

/-- Supply the htransfer premise of pearson_from_angular with
T z h = ∫ t, W z t * h t. The fixed kernel can include the cosine factor
and normalization in Fourier inversion. The domain J of the derivative
bounds contains the full closed evaluation interval in its interior. -/
theorem angular_fourier_transfer {n : ℕ} {S p g : ℝ} {U J : Set ℝ}
    (hS : 0 < S) (hp : 0 < p) (hp' : p < 1)
    (hopen : IsOpen J) (hsub : Icc 0 S ⊆ J)
    (a b c : V → ℝ) (x : ℝ → Fin (n+1) → ℝ)
    (W : V → V → ℝ) (f : ℝ → ℝ → V → ℝ)
    (hinv : ∀ z u, u ∈ U → ∀ r ∈ Icc 0 S,
      f r u z = ∫ t, W z t * angularCF (x u) p g a b c t r)
    (hmeas : ∀ z u, u ∈ U → ∀ j ≤ n, ∀ r ∈ J, AEStronglyMeasurable
      (fun t => W z t * iteratedDeriv j (angularCF (x u) p g a b c t) r) volume)
    (henv : ∀ z u, u ∈ U → ∀ j ≤ n, ∃ bound : V → ℝ, Integrable bound ∧
      ∀ t r, r ∈ J →
        ‖W z t * iteratedDeriv j (angularCF (x u) p g a b c t) r‖ ≤ bound t) :
    ∀ z w, w ∈ U → ∀ k : ℕ, k < n+1 →
      iteratedDerivWithin k (fun r => f r w z) (Icc 0 S) 0 =
        ∫ t, W z t * frequencyDerivative (x w) p g a b c k t := by
  intro z w hw k hk
  have smooth (t : V) : ContDiff ℝ n (angularCF (x w) p g a b c t) := by
    have h := angularLog_smooth hp hp' g (a t) (b t) n
    exact (contDiff_const.add (ContDiff.sum (s := Finset.univ)
      (fun i _ => h.comp (contDiff_const.mul contDiff_id)))).exp
  exact differentiated_inversion hS (W z) (angularCF (x w) p g a b c)
    (fun r => f r w z) hopen hsub (hinv z w hw) smooth (hmeas z w hw)
    (henv z w hw) (Nat.le_of_lt_succ hk) 0 (left_mem_Icc.mpr hS.le)

end Inversion


section Direct

open Set MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} {S η : ℝ}

/-- A second route to the |η| factor. Apply the mean value theorem to the
highest scale derivative before using Taylor's theorem on the difference.
This only needs ∂η ∂s^m and avoids a commutation hypothesis. -/
theorem reversed_mixed_bound {A s : ℝ} (hS : 0 < S) (hs : s ∈ Ioc 0 S) (hA : 0 ≤ A)
    (f : ℝ → ℝ → ℝ)
    (hsmooth : ∀ u ∈ uIcc 0 η, ContDiffOn ℝ (n + 1) (f u) (Icc 0 S))
    (hmatch : ∀ k : ℕ, k < n+1 →
      iteratedDerivWithin k (f η) (Icc 0 S) 0 = iteratedDerivWithin k (f 0) (Icc 0 S) 0)
    (hdiff : ∀ v ∈ Icc 0 S, ∀ u ∈ uIcc 0 η,
      DifferentiableAt ℝ (fun w => iteratedDerivWithin (n+1) (f w) (Icc 0 S) v) u)
    (hbound : ∀ v ∈ Icc 0 S, ∀ u ∈ uIcc 0 η,
      ‖deriv (fun w => iteratedDerivWithin (n+1) (f w) (Icc 0 S) v) u‖ ≤ A) :
    |f η s - f 0 s| ≤ A * |η| * s ^ (n+1) := by
  have hη := hsmooth η right_mem_uIcc
  have h0 := hsmooth 0 left_mem_uIcc
  have sub (k : ℕ) (hk : k ≤ n+1) (v : ℝ) (hv : v ∈ Icc 0 S) :
      iteratedDerivWithin k (f η - f 0) (Icc 0 S) v =
      iteratedDerivWithin k (f η) (Icc 0 S) v -
        iteratedDerivWithin k (f 0) (Icc 0 S) v := by
    have hle : (k : WithTop ℕ∞) ≤ n+1 := by exact_mod_cast hk
    exact iteratedDerivWithin_sub hv (uniqueDiffOn_Icc hS)
      (hη.of_le hle v hv) (h0.of_le hle v hv)
  refine fixed_taylor_bound (D := f η - f 0) hS hs (by positivity) (hη.sub h0) ?_ ?_
  · intro k hk
    rw [sub k hk.le _ (left_mem_Icc.mpr hS.le), hmatch k hk, sub_self]
  · intro v hv
    rw [sub (n+1) le_rfl v hv]
    have hb := Convex.norm_image_sub_le_of_norm_deriv_le
      (hdiff v hv) (hbound v hv) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    simpa only [sub_zero, Real.norm_eq_abs] using hb

/-- Combined conditional bound from ordinary inversion and the analytic
envelopes. The two root lists are compared only at the endpoints. Smooth
interpolation in η is needed for the envelope on the highest scale derivative.
For each s in the requested range the same constant works for both directions. -/
theorem pearson_from_inversion {p g A B : ℝ} {d : ℕ} {J : Set ℝ}
    (hS : 0 < S) (hp : 0 < p) (hp' : p < 1) (hA : 0 ≤ A) (hB : 0 < B)
    (hopen : IsOpen J) (hsub : Icc 0 S ⊆ J)
    (a b c : V → ℝ) (x : ℝ → Fin (n+1) → ℝ)
    (hroot : rootPoly (x η) = rootPoly (x 0) + Polynomial.C η)
    (W : V → V → ℝ) (f : ℝ → ℝ → V → ℝ)
    (hinv : ∀ z u, u ∈ ({0, η} : Set ℝ) → ∀ r ∈ Icc 0 S,
      f r u z = ∫ t, W z t * angularCF (x u) p g a b c t r)
    (hmeas : ∀ z u, u ∈ ({0, η} : Set ℝ) → ∀ j ≤ n, ∀ r ∈ J, AEStronglyMeasurable
      (fun t => W z t * iteratedDeriv j (angularCF (x u) p g a b c t) r) volume)
    (henv : ∀ z u, u ∈ ({0, η} : Set ℝ) → ∀ j ≤ n, ∃ bound : V → ℝ, Integrable bound ∧
      ∀ t r, r ∈ J →
        ‖W z t * iteratedDeriv j (angularCF (x u) p g a b c t) r‖ ≤ bound t)
    (hdens : ∀ s ∈ Ioc 0 S, Measurable (f s 0) ∧ Measurable (f s η))
    (hsmooth : ∀ z u, u ∈ uIcc 0 η →
      ContDiffOn ℝ (n + 1) (fun r => f r u z) (Icc 0 S))
    (hdiff : ∀ z v, v ∈ Icc 0 S → ∀ u ∈ uIcc 0 η, DifferentiableAt ℝ
      (fun w => iteratedDerivWithin (n+1) (fun r => f r w z) (Icc 0 S) v) u)
    (hbound : ∀ z v, v ∈ Icc 0 S → ∀ u ∈ uIcc 0 η,
      ‖deriv (fun w => iteratedDerivWithin (n+1) (fun r => f r w z) (Icc 0 S) v) u‖ ≤
        A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5))
    (hfloor : ∀ s ∈ Ioc 0 S, ∀ z,
      B * Real.exp (-2 * ‖z‖ ^ 2 / 3) ≤ min (f s 0 z) (f s η z)) :
    ∀ s ∈ Ioc 0 S,
      PearsonAtMost (f s 0) (f s η) (pearsonConstant V A B d * η ^ 2 * s ^ (2 * (n+1))) ∧
      PearsonAtMost (f s η) (f s 0) (pearsonConstant V A B d * η ^ 2 * s ^ (2 * (n+1))) := by
  have inversion := angular_fourier_transfer hS hp hp' hopen hsub a b c x W f hinv hmeas henv
  intro s hs
  have gap (z : V) : |f s η z - f s 0 z| ≤
      A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5) * |η| * s ^ (n+1) := by
    refine reversed_mixed_bound hS hs (by positivity) (fun u r => f r u z)
      (hsmooth z) ?_ (hdiff z) (hbound z)
    intro k hk
    rw [inversion z η (by simp) k hk, inversion z 0 (by simp) k hk]
    have same : frequencyDerivative (x η) p g a b c k =
        frequencyDerivative (x 0) p g a b c k :=
      funext fun t => (characteristic_match hroot hk hp hp' g (a t) (b t) (c t)).symm
    rw [same]
  constructor
  · exact pearson_bound hB (hdens s hs).1 (hdens s hs).2
      (fun z => (le_min_iff.mp (hfloor s hs z)).2)
      (fun z => (abs_sub_comm _ _).le.trans (gap z))
  · exact pearson_bound hB (hdens s hs).2 (hdens s hs).1
      (fun z => (le_min_iff.mp (hfloor s hs z)).1) gap

end Direct

end Calibration.Cancellation
