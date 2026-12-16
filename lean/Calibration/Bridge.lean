import Calibration.Envelope
import Calibration.Frequency
import Calibration.Inversion
import Calibration.AngularLower

/-!
# Construct the density input from ordinary radial mixture data

This separates the geometric change-of-variables problem from the higher
derivative estimates. A finite sum of exponentials with a radial quadratic
term can be checked without postulating either a derivative envelope or
a Fourier inversion formula.
-/
noncomputable section
namespace Calibration.Bridge
open MeasureTheory Set Directions Independent Inversion AngularLower Envelope Cancellation
open scoped FourierTransform RealInnerProductSpace
variable {Θ Ω E V ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace V] [CompactSpace V] [Fintype ι]
    {k n : ℕ} {p g S H δ : ℝ}

/-- The arguments v and r correspond to unit direction and radius. -/
def radial (a Q : ι → V → ℝ → ℝ → ℝ) (v : E → V) (s b : ℝ) (z : E) :=
  ∑ i, Real.exp (a i (v z) b s - ‖z‖ ^ 2 * Q i (v z) b s)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace V] [CompactSpace V] in
theorem floor (a Q : ι → V → ℝ → ℝ → ℝ) (v : E → V) (i : ι) (l : ℝ)
    {s b : ℝ} (hl : ∀ w, l ≤ a i w b s) (hq : ∀ w, Q i w b s ≤ 2/3) (z : E) :
    Real.exp l * Real.exp (-2 * ‖z‖^2 / 3) ≤ radial a Q v s b z := by
  rw [← Real.exp_add]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    Real.exp (a j (v z) b s - ‖z‖ ^ 2 * Q j (v z) b s))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))
  exact Real.exp_le_exp.mpr (by
    linarith [hl (v z), mul_le_mul_of_nonneg_left (hq (v z)) (sq_nonneg ‖z‖)])

set_option maxHeartbeats 1500000 in
/-- The remaining BG-specific inputs are a common change of variables,
a representation of the pushforward by radial Gaussian components, and
the indicated smoothness and ordinary spectral inequalities. The density
is certified for the supplied parameter family at each point. This keeps
the nuisance parameters fixed when the family is used in a limit. -/
theorem density (M : Model Θ Ω (k+1) n) (x : ℝ → Fin (k+1) → ℝ)
    (e : Vec n ≃ᵐ E) (L : E →L[ℝ] Vec n)
    (hL : ∀ t y, ⟪L t,y⟫ = 2 * Real.pi * ⟪e y,t⟫)
    (r : E → ℝ) (hr : Continuous r) (hd : 0 < δ) (hr' : ∀ t, r t ≤ -δ * ‖t‖^2)
    (hp : 0 < p) (hp' : p < 1) (hS : 0 < S)
    (a Q : ι → V → ℝ → ℝ → ℝ) (v : E → V)
    (ha : RegularJets (k+1) S H a) (hQ : RegularJets (k+1) S H Q)
    (hmin : ∀ i w b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S, 2/5 ≤ Q i w b s)
    (i₀ : ι) (l : ℝ)
    (hmax : ∀ s ∈ Icc 0 S, ∀ b ∈ Icc 0 H, ∀ w, l ≤ a i₀ w b s ∧ Q i₀ w b s ≤ 2/3)
    (hc : ∀ s ∈ Icc 0 S, ∀ b ∈ Icc 0 H, Continuous (radial a Q v s b))
    (y : ℝ → ℝ → Θ)
    (hmodel : ∀ s ∈ Icc 0 S, ∀ b ∈ Icc 0 H, let θ := y s b
      M.D θ = Angles.path M.hn g s (x b) ∧ M.p θ = p ∧
      (∀ t, -(1/2) * (M.noiseVar θ (L t) : ℝ) = r t) ∧
      (M.law θ).map e = volume.withDensity (fun z => ENNReal.ofReal (radial a Q v s b z))) :
    ∃ R : DensityInput E M.law M.D M.hn g x S H,
      ∀ s ∈ Ioc 0 S, ∀ b ∈ Icc 0 H,
        Likelihood.Density ((M.law (y s b)).map R.e) (R.f s b) := by
  let u := coord L ⟨0, by have := M.hn; omega⟩
  let w := coord L ⟨1, by have := M.hn; omega⟩
  have hcoord (i : Fin n) (t : E) : |coord L i t| ≤ ‖L‖ * ‖t‖ := by
    refine (abs_real_inner_le_norm (L t) (EuclideanSpace.single i (1 : ℝ))).trans ?_
    simpa using L.le_opNorm t
  have hfr := Frequency.angular_inputs (U := Icc 0 H) (J := univ)
    (a := u) (b := w) (W := kernel) x g hp hp' (norm_nonneg L)
    (L.continuous.inner continuous_const) (L.continuous.inner continuous_const)
    (hcoord _) (hcoord _) hr hd hr'
    (fun z => by unfold kernel; fun_prop) zero_le_one (fun _ _ => Real.abs_cos_le_one _)
  let f := radial a Q v
  have hfloor (s : ℝ) (hs : s ∈ Icc 0 S) (b : ℝ) (hb : b ∈ Icc 0 H) :=
    floor a Q v i₀ l (s := s) (b := b) (fun y => (hmax s hs b hb y).1)
      (fun y => (hmax s hs b hb y).2)
  have hpos (s : ℝ) (hs : s ∈ Icc 0 S) (b : ℝ) (hb : b ∈ Icc 0 H) (z : E) :
      0 < f s b z := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le (hfloor s hs b hb z)
  obtain ⟨A,hA,hbound⟩ := compact_mixture hS a Q ha hQ hmin
  refine ⟨⟨e,p,hp,hp',u,w,r,kernel,f,A,Real.exp l,2*((k+1)+1),hA,Real.exp_pos _,
    univ,isOpen_univ,subset_univ _,?_,hfr.1,hfr.2,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro z b hb s hs
    let θ := y s b
    obtain ⟨hθ,hpθ,hrθ,hdens⟩ := hmodel s hs b hb
    letI := M.probability θ
    haveI : IsProbabilityMeasure (M.law θ) :=
      isProbabilityMeasure_map (signal_measurable (M.source θ) (M.D θ)).aemeasurable
    haveI : IsProbabilityMeasure ((M.law θ).map e) := isProbabilityMeasure_map e.measurable.aemeasurable
    have hden : Likelihood.Density ((M.law θ).map e) (f s b) :=
      ⟨hpos s hs b hb,(hc s hs b hb).measurable,hdens⟩
    apply invert hp hp' hd hr' hden.integrable (hc s hs b hb) _ z
    intro t
    have hft := transform_angular M θ e L hL hden.meas
      (fun y => (hden.pos y).le) hdens hθ t
    rw [hpθ, show (fun q => -(1/2) * (M.noiseVar θ (L q) : ℝ)) = r from funext hrθ] at hft
    exact hft
  · exact fun s hs b hb => (hc s ⟨hs.1.le,hs.2⟩ b hb).measurable
  · intro z b _ s hs
    apply ContDiffAt.contDiffWithinAt
    exact ContDiffAt.sum (fun i _ =>
      ((ha.1 i (v z) b s hs).sub (contDiffAt_const.mul (hQ.1 i (v z) b s hs))).exp)
  · exact fun z s hs b hb => (hbound (v z) ‖z‖ b hb s hs).1
  · exact fun z s hs b hb => (hbound (v z) ‖z‖ b hb s hs).2
  · exact fun s hs => hfloor s ⟨hs.1.le,hs.2⟩
  · intro s hs b hb
    obtain ⟨hθ,_,_,hm⟩ := hmodel s ⟨hs.1.le,hs.2⟩ b hb
    exact ⟨y s b,hθ,hm⟩
  · intro s hs b hb
    have hs' := Ioc_subset_Icc_self hs
    exact ⟨hpos s hs' b hb,(hc s hs' b hb).measurable,(hmodel s hs' b hb).2.2.2⟩
end Calibration.Bridge
