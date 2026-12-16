import Calibration.Variance
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional Gaussian mixture identities

The input here is the scalar projection law, with one centered Gaussian per
activation subset. The all-inactive component may be a point mass. The noise
variance and squared projections are nonnegative reals. No distinctness of
the subset sums is imposed.
-/

noncomputable section

namespace Calibration.Features
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Real part of the Gaussian characteristic function, including variance zero. -/
theorem gaussian_cosine (v : ℝ≥0) (t : ℝ) :
    (∫ x : ℝ, Real.cos (t*x) ∂gaussianReal 0 v) = Real.exp (-(v : ℝ) * t^2 / 2) := by
  let f := fun x : ℝ => Complex.exp (((t*x : ℝ) : ℂ) * Complex.I)
  have hi : Integrable f (gaussianReal 0 v) := by
    have hf : Continuous f := by unfold f; fun_prop
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I (t*x)).le
  have he : (∫ x, f x ∂gaussianReal 0 v) = ((Real.exp (-(v : ℝ)*t^2 / 2) : ℝ) : ℂ) := by
    have h : (∫ x, f x ∂gaussianReal 0 v) = charFun (gaussianReal 0 v) t := by
      rw [charFun_apply_real]
      simp [f]
    rw [h, charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hr := integral_re hi
  rw [he] at hr
  simpa only [RCLike.re_eq_complex_re, f, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using hr

variable {m : ℕ}

def weight (p : ℝ) (s : Finset (Fin m)) : ℝ :=
  p ^ s.card * (1-p) ^ sᶜ.card

def variance (d : ℝ≥0) (a : Fin m → ℝ≥0) (s : Finset (Fin m)) : ℝ≥0 :=
  d + ∑ i ∈ s, a i

theorem weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : Finset (Fin m)) :
    0 ≤ weight p s :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

theorem weight_sum (p : ℝ) (m : ℕ) : (∑ s : Finset (Fin m), weight p s) = 1 := by
  simpa [weight] using
    (Fintype.prod_add (fun _ : Fin m => p) (fun _ => 1-p)).symm

/-- The scalar BG law as a finite mixture, indexed by all subsets of the m sources. -/
def mixture (p : ℝ) (d : ℝ≥0) (a : Fin m → ℝ≥0) : Measure ℝ :=
  ∑ s : Finset (Fin m), ENNReal.ofReal (weight p s) • gaussianReal 0 (variance d a s)

/-- The law is normalized for every activation probability in [0,1]. -/
theorem mixture_probability {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (d : ℝ≥0) (a : Fin m → ℝ≥0) :
    IsProbabilityMeasure (mixture p d a) := by
  constructor
  unfold mixture
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => weight_nonneg h0 h1 i), weight_sum,
    ENNReal.ofReal_one]

def laplace (p : ℝ) (d : ℝ≥0) (a : Fin m → ℝ≥0) (r : ℝ) : ℝ :=
  ∑ s : Finset (Fin m), weight p s * Real.exp (-r * (variance d a s : ℝ))

/-- Integrating a cosine is the Laplace transform of the discrete variance law. -/
theorem mixture_cosine {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (d : ℝ≥0) (a : Fin m → ℝ≥0)
    (t : ℝ) : (∫ x : ℝ, Real.cos (t*x) ∂mixture p d a) = laplace p d a (t^2/2) := by
  have hi (s : Finset (Fin m)) :
      Integrable (fun x => Real.cos (t*x)) (gaussianReal 0 (variance d a s)) := by
    have hf : Continuous (fun x => Real.cos (t*x)) := Real.continuous_cos.comp
      (continuous_const.mul continuous_id)
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)
  unfold mixture laplace
  rw [integral_finset_sum_measure (fun i _ => (hi i).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (weight_nonneg h0 h1 _),
      smul_eq_mul, gaussian_cosine]
  congr 2
  ring

/-- The equivalent product representation. -/
theorem laplace_factorization (p : ℝ) (d : ℝ≥0) (a : Fin m → ℝ≥0) (r : ℝ) :
    laplace p d a r =
      Real.exp (-r * d) * ∏ i, (p * Real.exp (-r * a i) + (1-p)) := by
  unfold laplace
  rw [Fintype.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← Real.exp_sum, ← Finset.mul_sum]
  simp only [variance, NNReal.coe_add, NNReal.coe_sum, weight, mul_add, Real.exp_add]
  ring

/-- Equation (cos) at radial frequency √(2 c ℓ), as a moment identity. -/
theorem radial_moment {p c : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hc : 0 ≤ c)
    (d : ℝ≥0) (a : Fin m → ℝ≥0) (l : ℕ) :
    (∫ x : ℝ, Real.cos (Real.sqrt (2*c*l)*x) ∂mixture p d a) =
      ∑ s : Finset (Fin m), weight p s * (Real.exp (-c * variance d a s))^l := by
  rw [mixture_cosine h0 h1, Real.sq_sqrt (by positivity)]
  unfold laplace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_nat_mul]
  congr 2
  ring


open Calibration.Moments

def active (m : ℕ) : Finset (Finset (Fin m)) := Finset.univ.erase ∅

def value (d : ℝ≥0) (a : Fin m → ℝ≥0) (s : Finset (Fin m)) : ℝ := variance d a s

/-- Aggregate coincident nonempty subset sums. Keep the empty subset separate
to track its weight even when a projection vanishes. -/
def atoms (p : ℝ) (d : ℝ≥0) (a : Fin m → ℝ≥0) : Law :=
  ⟨d, (1-p)^m, ((active m).image (value d a)).toList,
    fun x => ∑ s ∈ active m with value d a s = x, weight p s⟩

theorem atom_eval (p : ℝ) (d : ℝ≥0) (a : Fin m → ℝ≥0) (f : ℝ → ℝ) :
    (atoms p d a).eval f = ∑ s : Finset (Fin m), weight p s * f (value d a s) := by
  have hw (w : ℝ → ℝ) (l : List ℝ) : weighted w f l = (l.map (fun x => w x * f x)).sum := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [weighted, ih]
  have hzero : weight p (∅ : Finset (Fin m)) = (1-p)^m := by simp [weight]
  have hval : value d a ∅ = d := by simp [value,variance]
  rw [← Finset.add_sum_erase Finset.univ (fun s => weight p s * f (value d a s))
    (Finset.mem_univ ∅), hzero, hval]
  unfold Law.eval atoms
  dsimp only
  rw [hw, Finset.sum_map_toList]
  congr 1
  apply Finset.sum_image'
  intro x _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.mp hs).2]

theorem atom_size (p : ℝ) (d : ℝ≥0) (a : Fin m → ℝ≥0) :
    (atoms p d a).tail.length + 1 ≤ 2^m := by
  simp only [atoms, Finset.length_toList]
  apply (Nat.add_le_add_right Finset.card_image_le 1).trans
  unfold active
  rw [Finset.card_erase_add_one (Finset.mem_univ _)]
  simp

theorem atom_total (p : ℝ) (d : ℝ≥0) (a : Fin m → ℝ≥0) :
    (atoms p d a).eval (fun _ => 1) = 1 := by
  simpa [atom_eval] using weight_sum p m

theorem atom_valid {p H δ w₀ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (d : ℝ≥0) (a : Fin m → ℝ≥0) (hw : w₀ ≤ (1-p)^m)
    (hH : (d : ℝ) + ∑ i, (a i : ℝ) ≤ H) (ha : ∀ i, δ ≤ a i) :
    Valid (atoms p d a) (2^m) H δ w₀ := by
  have htail (x : ℝ) (hx : x ∈ (atoms p d a).tail) :
      ∃ s ∈ active m, value d a s = x := by
    simpa only [atoms,Finset.mem_toList,Finset.mem_image] using hx
  refine ⟨atom_size p d a, d.coe_nonneg, ?_, hw, ?_, ?_, ?_, ?_, atom_total p d a⟩
  · exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (a i).coe_nonneg)).trans hH
  · exact pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ h0)
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := htail x hx
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
    simp only [atoms,value,variance,NNReal.coe_add,NNReal.coe_sum]
    exact add_le_add le_rfl ((ha i).trans (Finset.single_le_sum (fun k _ => (a k).coe_nonneg) hi))
  · intro x hx
    obtain ⟨s,_,rfl⟩ := htail x hx
    simp only [value,variance,NNReal.coe_add,NNReal.coe_sum]
    exact (add_le_add le_rfl (Finset.sum_le_univ_sum_of_nonneg (fun i => (a i).coe_nonneg))).trans hH
  · intro x _
    dsimp [atoms]
    exact Finset.sum_nonneg fun s _ => weight_nonneg h0 h1 s

/-- The analytic input required by `Variance.moment_lift`, evaluated directly
under the finite Gaussian mixture. -/
theorem feature_identity {p c : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hc : 0 ≤ c)
    (d : ℝ≥0) (a : Fin m → ℝ≥0) (l : ℕ) :
    (∫ x : ℝ, Real.cos (Real.sqrt (2*c*l)*x) ∂mixture p d a) =
      Variance.feature c (atoms p d a) l := by
  rw [mixture_cosine h0 h1, Real.sq_sqrt (by positivity), Variance.feature, atom_eval]
  unfold laplace value
  refine Finset.sum_congr rfl fun _ _ => ?_
  congr 2
  ring


def radialCosine (c : ℝ) (l : ℕ) (x : ℝ) := Real.cos (Real.sqrt (2*c*l) * x)

/-- Projecting an observation with the stated Gaussian-mixture marginal gives
exactly the discrete feature used by the inverse argument. -/
theorem projection_identity {A : Type*} [MeasurableSpace A] (P : Measure A)
    {Y : A → ℝ} (hY : Measurable Y)
    {p c : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hc : 0 ≤ c)
    (d : ℝ≥0) (a : Fin m → ℝ≥0) (hproj : P.map Y = mixture p d a) (l : ℕ) :
    (∫ x, radialCosine c l (Y x) ∂P) = Variance.feature c (atoms p d a) l := by
  have hf : Continuous (radialCosine c l) := Real.continuous_cos.comp
      (continuous_const.mul continuous_id)
  rw [← integral_map hY.aemeasurable hf.aestronglyMeasurable, hproj]
  exact feature_identity h0 h1 hc d a l

/-- A radius-uniform activation bound from radial cosine data under the two
directional Gaussian mixture laws. Here m = k+1 and b ≤ 1-p, 1-p'. -/
theorem activation_from_cosines {c H δ b : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hδ : 0 < δ) (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p p' : ℝ) (d d' : ℝ≥0) (a a' : Fin (k+1) → ℝ≥0),
      0 ≤ p → 0 ≤ p' → b ≤ 1-p → b ≤ 1-p' →
      (d : ℝ) + ∑ i, (a i : ℝ) ≤ H → (d' : ℝ) + ∑ i, (a' i : ℝ) ≤ H →
      (∀ i, δ ≤ a i) → (∀ i, δ ≤ a' i) →
      ∀ η : ℝ, 0 ≤ η →
      (∀ l : ℕ, 1 ≤ l → l ≤ 2 * 2^(k+1)-1 →
        |(∫ x : ℝ, radialCosine c l x ∂mixture p d a) -
         (∫ x : ℝ, radialCosine c l x ∂mixture p' d' a')| ≤ η) →
      |p-p'| ≤ C*η := by
  obtain ⟨C,hC,hu⟩ := Variance.activation_from_radial hc hH hδ (pow_pos hb (k+1))
    hb (2^(k+1)) k
  refine ⟨C,hC,?_⟩
  intro p p' d d' a a' h0 h0' hp hp' hd hd' ha ha' η hη hclose
  have h1 : p ≤ 1 := by linarith
  have h1' : p' ≤ 1 := by linarith
  have hμ := atom_valid h0 h1 d a (pow_le_pow_left₀ hb.le hp (k+1)) hd ha
  have hν := atom_valid h0' h1' d' a' (pow_le_pow_left₀ hb.le hp' (k+1)) hd' ha'
  apply hu _ _ hμ hν _ _ _ hp hp' rfl rfl hη
  intro l hl hl'
  rw [← feature_identity h0 h1 hc.le, ← feature_identity h0' h1' hc.le]
  exact hclose l hl hl'

end Calibration.Features
