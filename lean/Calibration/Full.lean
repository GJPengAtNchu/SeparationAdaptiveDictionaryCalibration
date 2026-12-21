import Calibration.Factor
import Calibration.Whitening
import Calibration.Gaussian
import Calibration.Mixture
import Calibration.Smooth
import Calibration.Window
import Calibration.Paper
import Calibration.Bridge
import Calibration.Spectral

/-!
# Full dictionary classes

The unrestricted dictionary class allows any admissible list of columns
at fixed nuisance parameters. A positive definite covariance can then be
used on the entire angular subfamily.
-/
noncomputable section
namespace Calibration.Full
open MeasureTheory Set Directions Independent Spectral Targets Support
open scoped RealInnerProductSpace
variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {m n k : ℕ}

/-- Explicit form of the absence of geometric restrictions in Section 2. -/
def Unrestricted (M : Model Θ Ω m n) : Prop :=
  ∀ θ (D : Fin m → Vec n), (∀ i, ‖D i‖ ∈ Icc M.g M.G) →
    ∃ y, M.D y = D ∧ M.p y = M.p θ ∧ M.cov y = M.cov θ

def PositiveNoise (M : Model Θ Ω m n) : Prop :=
  ∃ θ, ∀ y, y ≠ 0 → 0 < ⟪y,M.cov θ y⟫

def axis₁ (h : 2 ≤ n) (g : ℝ) : Vec n :=
  g • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1:ℝ)
def axis₂ (h : 2 ≤ n) (g : ℝ) : Vec n :=
  g • EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1:ℝ)

theorem angular_map (e : Vec n ≃L[ℝ] Vec n) (h : 2 ≤ n) (g s : ℝ)
    (x : ℝ → Fin m → ℝ) (b : ℝ) :
    (fun i => e (Angles.path h g s (x b) i)) =
      angular (e (axis₁ h g)) (e (axis₂ h g)) x s b := by
  funext i
  simp only [Angles.path, Angles.direction, angular, axis₁, axis₂, map_smul, map_add,
    smul_add, smul_smul, mul_comm g]

theorem cov_symm (N : Vec n →L[ℝ] Vec n) (hs : ∀ x y, ⟪x,N y⟫ = ⟪y,N x⟫)
    (d : Fin m → Vec n) (A : Finset (Fin m)) (x y : Vec n) :
    ⟪x,covariance N d A y⟫ = ⟪y,covariance N d A x⟫ := by
  simp only [covariance, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    inner_add_right, inner_sum, ContinuousLinearMap.smulRight_apply, innerSL_apply,
    real_inner_smul_right]
  rw [hs x y]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (d i) y,real_inner_comm (d i) x,mul_comm]

theorem cov_pos (N : Vec n →L[ℝ] Vec n) (hp : ∀ x, x ≠ 0 → 0 < ⟪x,N x⟫)
    (d : Fin m → Vec n) (A : Finset (Fin m)) (x : Vec n) (hx : x ≠ 0) :
    0 < ⟪x,covariance N d A x⟫ := by
  rw [covariance_form]
  exact add_pos_of_pos_of_nonneg (hp x hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem realize (M : Model Θ Ω (k+1) n) (hfull : Unrestricted M)
    (θ : Θ) (s : ℝ) (x : Fin (k+1) → ℝ) :
    ∃ y, M.D y = Angles.path M.hn M.g s x ∧ M.p y = M.p θ ∧ M.cov y = M.cov θ := by
  apply hfull θ
  intro i
  rw [Angles.path_gain M.hn M.hg]
  exact ⟨le_rfl, (M.gains θ i).1.trans (M.gains θ i).2⟩

set_option maxHeartbeats 2000000 in
/-- Analytic control for a prescribed family. Only the angular lists need be
analytic, and they need not be polynomial roots at intermediate parameters.
The parameter representatives can be arbitrary at fixed gain, activation
and covariance. -/
theorem chart (M : Model Θ Ω (k+1) n) (θ : Θ)
    (hpd : ∀ y, y ≠ 0 → 0 < ⟪y,M.cov θ y⟫)
    {g : ℝ} {z : ℝ → (Fin (k+1) → ℝ) → Θ}
    (hz : ∀ s h, M.D (z s h) = Angles.path M.hn g s h ∧
      M.p (z s h) = M.p θ ∧ M.cov (z s h) = M.cov θ)
    (x : ℝ → Fin (k+1) → ℝ) {S₀ H : ℝ} (hS₀ : 0 < S₀)
    (han : ∀ b ∈ Icc 0 H, ∀ i, AnalyticAt ℝ (fun t => x t i) b) :
    ∃ T : ℝ, 0 < T ∧ T ≤ S₀ ∧ ∃ R : AngularLower.DensityInput (Vec n) M.law M.D M.hn g x T H,
      ∀ s ∈ Ioc 0 T, ∀ b ∈ Icc 0 H,
        Likelihood.Density ((M.law (z s (x b))).map R.e) (R.f s b) := by
  obtain ⟨hp,hp'⟩ := M.activation θ
  obtain ⟨e,L,N,hL,hNs,hNp,hN,hid⟩ := Whitening.exists_map (m:=k+1)
    (M.cov θ) (M.symmetric θ) hpd (axis₁ M.hn g)
  let u := e (axis₁ M.hn g)
  let v := e (axis₂ M.hn g)
  let E := e.toHomeomorph.toMeasurableEquiv
  obtain ⟨F,hF⟩ := Inversion.scaled_adjoint e.toContinuousLinearMap
  obtain ⟨δ,hδ,hdec⟩ := Inversion.noise_decay E F hF (M.cov θ) hpd
  let r := fun t => -(1/2) * ⟪F t,M.cov θ (F t)⟫
  have hr : Continuous r := continuous_const.mul
    (F.continuous.inner ((M.cov θ).continuous.comp F.continuous))
  have hcont (i : Fin (k+1)) : ContinuousOn (fun b => x b i) (Icc 0 H) :=
    fun b hb => (han b hb i).continuousAt.continuousWithinAt
  have hsym : ∀ z y, ⟪z,N y⟫ = ⟪N z,y⟫ := fun z y => (hNs z y).trans (real_inner_comm _ _)
  have hdet (s b : ℝ) (i : Finset (Fin (k+1))) :
      0 < (covariance N (angular u v x s b) i).det :=
    Factor.det_pos _ (cov_symm N hNs _ _) (cov_pos N hNp _ _)
  obtain ⟨S,l,hS,hS',hmin,hmax⟩ := Window.bounds hp hp' hS₀ N hNp hsym u v x hcont hid
  obtain ⟨ha,hQ⟩ := Smooth.jets (S:=S) hp hp' N u v x han hdet
  refine ⟨S,hS,hS',?_⟩
  letI : CompactSpace (Smooth.U n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine Bridge.density M x E F hF r hr hδ hdec hp hp' hS _ _
    (Smooth.direction M.hn) ha hQ hmin Finset.univ l hmax ?_ (fun s b => z s (x b)) ?_
  · exact fun s _ b _ => Smooth.radial_continuous M.hn hp hp' N u v x hdet s b
  intro s _ b _
  let y := z s (x b)
  obtain ⟨hy,hpy,hcy⟩ := hz s (x b)
  refine ⟨hy,hpy,?_,?_⟩
  · intro t
    change -(1/2) * ⟪F t, M.cov y (F t)⟫ = _
    rw [hcy]
  · have hden := Mixture.density M y e L N hL hNs hNp
      (fun t => by rw [hcy]; exact hN t)
    rw [hpy,hy,angular_map] at hden
    rw [Smooth.radial_eq M.hn hp hp' N u v x hdet s b]
    exact hden

set_option maxHeartbeats 2000000 in
/-- The angular submodel, without any extra analytic assumption. -/
theorem regular (M : Model Θ Ω (k+1) n)
    (hfull : Unrestricted M) (hnoise : PositiveNoise M) (h : Fin (k+1) → ℝ) :
    AngularLower.Regular (Vec n) M.law M.D M.hn M.g h := by
  obtain ⟨θ,hpd⟩ := hnoise
  choose z hz using realize M hfull θ
  intro x S₀ H _ hS₀ hH hx
  have han (b : ℝ) (hb : b ∈ Icc 0 H) :=
    (hx b (by rw [abs_of_nonneg hb.1]; exact hb.2)).1
  obtain ⟨T,hT,hTS,R,_⟩ := chart M θ hpd (z := z) hz x hS₀ han
  exact ⟨T,H,hT,hTS,hH,le_rfl,⟨R⟩⟩

variable [Nonempty Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Theorem 2.2(iii) for the four full-sample risks. Each target has a
single pair of cutoffs and point-risk constants valid for every level. -/
theorem sharp_uniform (M : Model Θ Ω (k+1) n) (hfull : Unrestricted M)
    (hnoise : PositiveNoise M) :
    let e := M.experiment zero_lt_one (positive_nodes _).1
    Guarantees.UniformSharp e (fun θ => factorMultiset (M.D θ)) ∧
    Guarantees.UniformSharp e (fun θ => rayMultiset (M.D θ)) ∧
    Guarantees.UniformSharp e (fun θ => factorSet (M.D θ)) ∧
    Guarantees.UniformSharp e (fun θ => raySet (M.D θ)) :=
  Guarantees.uniform_all_four (M.experiment zero_lt_one (positive_nodes _).1)
    M.hg _ (positive_nodes _).1 (regular M hfull hnoise _)

/-- Theorems 2.1(iii), 2.2(iii), Corollary 5.1 and the uniform sample
complexities on the full BG class. Alpha is fixed strictly between zero
and one half. The upper theorem Paper.upper requires neither premise. -/
theorem sharp (M : Model Θ Ω (k+1) n) (hfull : Unrestricted M)
    (hnoise : PositiveNoise M) {α : ℝ} (hα : 0 < α) (hh : α < 1/2) :
    Paper.RatesAndSizes M (fun θ => factorMultiset (M.D θ)) α ∧
    Paper.RatesAndSizes M (fun θ => rayMultiset (M.D θ)) α ∧
    Paper.RatesAndSizes M (fun θ => factorSet (M.D θ)) α ∧
    Paper.RatesAndSizes M (fun θ => raySet (M.D θ)) α :=
  Paper.sharp M hα hh M.hg _ (positive_nodes _).1 (regular M hfull hnoise _)

end Calibration.Full
