import Calibration.Spectral
import Calibration.Envelope
import Calibration.Bridge

/-!
# Smoothness and radial representation of the angular Gaussian mixture

The functions a and Q absorb the mixture weight and evaluate the
half-precision form on unit directions, respectively.
-/
noncomputable section
namespace Calibration.Smooth
open Set Metric Directions Spectral Envelope
open scoped RealInnerProductSpace ContDiff
variable {m n : ℕ} {p S H : ℝ}

abbrev U (n : ℕ) := Metric.sphere (0 : Vec n) 1

def a (p : ℝ) (N : Vec n →L[ℝ] Vec n) (u v : Vec n) (x : ℝ → Fin m → ℝ)
    (i : Finset (Fin m)) (_w : U n) (b s : ℝ) :=
  Real.log (weight p i * (1 / Real.sqrt ((2 * Real.pi) ^ Module.finrank ℝ (Vec n) *
    (covariance N (angular u v x s b) i).det)))

def Q (N : Vec n →L[ℝ] Vec n) (u v : Vec n) (x : ℝ → Fin m → ℝ)
    (i : Finset (Fin m)) (w : U n) (b s : ℝ) :=
  ⟪w.val, (covariance N (angular u v x s b) i).inverse w.val⟫ / 2


/-- At zero choose the first coordinate direction. The radial value there
is independent of this choice. -/
def direction (hn : 2 ≤ n) (z : Vec n) : U n := by
  by_cases hz : z = 0
  · exact ⟨EuclideanSpace.single ⟨0, by omega⟩ (1:ℝ), by simp [U]⟩
  · have hp := norm_pos_iff.mpr hz
    exact ⟨‖z‖⁻¹ • z, by
      rw [U, mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']⟩

theorem recover (hn : 2 ≤ n) (z : Vec n) : ‖z‖ • (direction hn z).val = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [direction, dif_neg hz]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _

theorem radial_eq (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (N : Vec n →L[ℝ] Vec n) (u v : Vec n) (x : ℝ → Fin m → ℝ)
    (hdet : ∀ s b i, 0 < (covariance N (angular u v x s b) i).det) (s b : ℝ) :
    Bridge.radial (a p N u v x) (Q N u v x) (direction hn) s b =
      fun z => ∑ i, weight p i * gaussian (covariance N (angular u v x s b) i) z := by
  funext z
  unfold Bridge.radial
  apply Finset.sum_congr rfl
  intro i _
  let A := covariance N (angular u v x s b) i
  have hq : ‖z‖ ^ 2 * Q N u v x i (direction hn z) b s = ⟪z,A.inverse z⟫/2 := by
    calc
      _ = ⟪‖z‖ • (direction hn z).val, A.inverse (‖z‖ • (direction hn z).val)⟫ / 2 := by
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        unfold Q A
        ring
      _ = _ := by rw [recover]
  have hw : 0 < weight p i := mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
  have hd := hdet s b i
  rw [sub_eq_add_neg, hq, Real.exp_add, a, Real.exp_log (by positivity), gaussian, neg_div,
    mul_assoc]

theorem radial_continuous (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (N : Vec n →L[ℝ] Vec n) (u v : Vec n) (x : ℝ → Fin m → ℝ)
    (hdet : ∀ s b i, 0 < (covariance N (angular u v x s b) i).det) (s b : ℝ) :
    Continuous (Bridge.radial (a p N u v x) (Q N u v x) (direction hn) s b) := by
  rw [radial_eq hn hp hp' N u v x hdet s b]
  apply continuous_finset_sum
  intro i _
  unfold gaussian
  exact continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
    ((continuous_id.inner (ContinuousLinearMap.continuous _)).neg.div_const _)))

section Generic
variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {t : T} {A : T → E →L[ℝ] E}

/-- Expand the determinant in a fixed basis so that smoothness follows from
finite products of continuous linear coordinate evaluations. -/
theorem det_smooth (hA : ContDiffAt ℝ ∞ A t) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) t := by
  let B := Module.finBasis ℝ E
  unfold ContinuousLinearMap.det
  simp_rw [← LinearMap.det_toMatrix B, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  exact ((B.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt).comp
    (f := fun y => A y (B i)) t (hA.clm_apply contDiffAt_const)

theorem normal_smooth {c : ℝ} (hc : 0 < c) (hA : ContDiffAt ℝ ∞ A t)
    (hd : 0 < (A t).det) :
    ContDiffAt ℝ ∞ (fun y => Real.log (c * (1 / Real.sqrt
      ((2 * Real.pi) ^ Module.finrank ℝ E * (A y).det)))) t := by
  have hp : 0 < (2 * Real.pi) ^ Module.finrank ℝ E * (A t).det := by positivity
  exact (contDiffAt_const.mul (contDiffAt_const.div
    ((contDiffAt_const.mul (det_smooth hA)).sqrt hp.ne')
    (Real.sqrt_pos_of_pos hp).ne')).log (by positivity)

theorem precision_smooth {w : T → E} (hw : ContDiffAt ℝ ∞ w t)
    (hA : ContDiffAt ℝ ∞ A t) (hd : 0 < (A t).det) :
    ContDiffAt ℝ ∞ (fun y => ⟪w y, (A y).inverse (w y)⟫ / 2) t := by
  have hinv : (A t).IsInvertible :=
    ⟨((A t).toLinearMap.equivOfDetNeZero hd.ne').toContinuousLinearEquiv, rfl⟩
  have h : ContDiffAt ℝ ∞ (fun y => (A y).inverse) t :=
    hinv.contDiffAt_map_inverse.comp t hA
  exact (((innerSL ℝ).contDiff.contDiffAt.comp t hw).clm_apply (h.clm_apply hw)).div
    contDiffAt_const (by norm_num)

omit [FiniteDimensional ℝ E] in
theorem covariance_smooth (N : E →L[ℝ] E) {d : T → Fin m → E}
    (hd : ∀ i, ContDiffAt ℝ ∞ (fun y => d y i) t) (i : Finset (Fin m)) :
    ContDiffAt ℝ ∞ (fun y => covariance N (d y) i) t := by
  unfold covariance
  apply contDiffAt_const.add
  apply ContDiffAt.sum
  intro j _
  have hf : ContDiffAt ℝ ∞ (fun y => innerSL ℝ (d y j)) t :=
    (innerSL ℝ).contDiff.contDiffAt.comp t (hd j)
  exact ((ContinuousLinearMap.smulRightL ℝ E E).contDiff.contDiffAt.comp t hf).clm_apply (hd j)

omit [FiniteDimensional ℝ E] in
theorem angular_smooth (u v : E) (x : ℝ → Fin m → ℝ) (s b : T → ℝ)
    (hs : ContDiffAt ℝ ∞ s t) (hx : ∀ j, ContDiffAt ℝ ∞ (fun y => x (b y) j) t) (j : Fin m) :
    ContDiffAt ℝ ∞ (fun y => angular u v x (s y) (b y) j) t :=
  ((hs.mul (hx j)).cos.smul contDiffAt_const).add
    ((hs.mul (hx j)).sin.smul contDiffAt_const)

end Generic

set_option maxHeartbeats 180000 in
/-- Supply both smoothness conditions of Bridge.density. Real analyticity
is needed only on the perturbation interval, with no constraints on the
scale interval. At other perturbations the scale variable remains smooth. -/
theorem jets (hp : 0 < p) (hp' : p < 1)
    (N : Vec n →L[ℝ] Vec n) (u v : Vec n) (x : ℝ → Fin m → ℝ)
    (hx : ∀ b ∈ Icc 0 H, ∀ i, AnalyticAt ℝ (fun y => x y i) b)
    (hdet : ∀ s b i, 0 < (covariance N (angular u v x s b) i).det) :
    RegularJets m S H (a p N u v x) ∧ RegularJets m S H (Q N u v x) := by
  let A := fun i b s => covariance N (angular u v x s b) i
  let f := fun (i : Finset (Fin m)) (_w : Vec n) (b s : ℝ) =>
    Real.log (weight p i * (1 / Real.sqrt ((2 * Real.pi) ^ Module.finrank ℝ (Vec n) *
      (A i b s).det)))
  let g := fun (i : Finset (Fin m)) (w : Vec n) (b s : ℝ) => ⟪w,(A i b s).inverse w⟫/2
  have hw (i : Finset (Fin m)) : 0 < weight p i :=
    mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
  have hs (i : Finset (Fin m)) (b s : ℝ) : ContDiffAt ℝ ∞ (A i b) s :=
    covariance_smooth N (d := fun t => angular u v x t b)
      (angular_smooth u v x id (fun _ => b) contDiffAt_id (fun _ => contDiffAt_const)) i
  have hj (i : Finset (Fin m)) (w : Vec n) (b : ℝ) (hb : b ∈ Icc 0 H) (s : ℝ) :
      ContDiffAt ℝ ∞ (fun t : Vec n × ℝ × ℝ => A i t.2.1 t.2.2) (w,b,s) := by
    refine covariance_smooth (T := Vec n × ℝ × ℝ) (t := (w,b,s)) N (d := fun t => angular u v x t.2.2 t.2.1) ?_ i
    refine angular_smooth (T := Vec n × ℝ × ℝ) (t := (w,b,s)) u v x (fun t => t.2.2) (fun t => t.2.1) contDiffAt_snd.snd ?_
    intro j
    exact (hx b hb j).contDiffAt.comp (f := fun t : Vec n × ℝ × ℝ => t.2.1)
      (w,b,s) contDiffAt_snd.fst
  constructor
  · refine regular_of_smooth f (fun w : U n => w.val) continuous_subtype_val ?_ ?_
    · intro i _ b s _
      exact (normal_smooth (hw i) (hs i b s) (hdet s b i)).of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
    · intro i w b hb s _
      exact normal_smooth (hw i) (hj i w.val b hb s) (hdet s b i)
  · refine regular_of_smooth g (fun w : U n => w.val) continuous_subtype_val ?_ ?_
    · intro i w b s _
      exact (precision_smooth (w := fun _ => w.val) contDiffAt_const
        (hs i b s) (hdet s b i)).of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
    · intro i w b hb s _
      exact precision_smooth (w := fun t : Vec n × ℝ × ℝ => t.1) contDiffAt_fst
        (hj i w.val b hb s) (hdet s b i)

end Calibration.Smooth
