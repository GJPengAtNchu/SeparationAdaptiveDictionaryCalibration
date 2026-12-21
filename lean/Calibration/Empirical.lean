import Calibration.Visibility
import Calibration.Concrete

/-! Equality of empirical laws implies equality of one-sample mixed second
moments if the population means coincide. This holds at every positive N. -/
noncomputable section
namespace Calibration.Empirical
open MeasureTheory ProbabilityTheory Directions Independent Upper Features
open scoped RealInnerProductSpace
variable {N n m q : ℕ}

def wave (v x : Vec n) := Real.cos ⟪v,x⟫
theorem cont (v : Vec n) : Continuous (wave v) :=
  Real.continuous_cos.comp (continuous_const.inner continuous_id)

variable (P : Measure (Vec n)) [IsProbabilityMeasure P]
def mean (v : Vec n) := ∫ x, wave v x ∂P
def cross (v u : Vec n) := ∫ x, wave v x * wave u x ∂P
theorem int_wave (v : Vec n) : Integrable (wave v) P :=
  (integrable_const (1:ℝ)).mono' (cont v).aestronglyMeasurable
    (ae_of_all _ fun _ => Real.abs_cos_le_one _)
theorem cross_eq (v u : Vec n) :
    cross P v u = (mean P (v+u) + mean P (v-u))/2 := by
  unfold cross mean
  rw [← integral_add (int_wave _ _) (int_wave _ _),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [wave,inner_add_left,inner_sub_left,Real.cos_add,Real.cos_sub]
  ring

abbrev samples (P : Measure (Vec n)) (N : ℕ) := Measure.pi (fun _ : Fin N => P)
def pair (P : Measure (Vec n)) (v u : Vec n) (i j : Fin N) :=
  ∫ w, wave v (w i) * wave u (w j) ∂samples P N
theorem coord (v : Vec n) (i : Fin N) :
    (∫ w, wave v (w i) ∂samples P N) = mean P v := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable (cont v).aestronglyMeasurable,
    samples,product_eval]
  rfl

theorem pair_eq (v u : Vec n) (i j : Fin N) :
    pair P v u i j = if j = i then cross P v u else mean P v * mean P u := by
  unfold pair
  split
  · subst j
    rw [← integral_map (show Measurable (fun w : Fin N → Vec n => w i) from measurable_pi_apply i).aemeasurable
      ((cont v).mul (cont u)).aestronglyMeasurable,samples,product_eval]
    rfl
  · rename_i h
    have hi := ((product_independent P N).indepFun (Ne.symm h)).comp
      (cont v).measurable (cont u).measurable
    rw [← coord P v i,← coord P u j]
    exact hi.integral_mul (((cont v).comp (continuous_apply i)).aestronglyMeasurable)
      (((cont u).comp (continuous_apply j)).aestronglyMeasurable)

variable {J : Type} [Fintype J]
def stat (a : J → Vec n) (N : ℕ) :=
  (samples P N).map (empirical (fun j => wave (a j)))
theorem moment (a : J → Vec n) (N : ℕ) (j l : J) :
    (∫ z, z j * z l ∂stat P a N) =
      (∑ i : Fin N, ∑ k : Fin N, pair P (a j) (a l) i k) / ((N:ℝ) * N) := by
  have hm : Measurable (empirical (N:=N) (fun j => wave (a j))) :=
    measurable_pi_lambda _ fun r => (Finset.measurable_sum _ fun i _ =>
      (cont (a r)).measurable.comp (measurable_pi_apply i)).div_const _
  have hi (i k : Fin N) : Integrable (fun w => wave (a j) (w i) * wave (a l) (w k))
      (samples P N) := by
    apply (integrable_const (1:ℝ)).mono'
      ((((cont _).comp (continuous_apply i)).mul
        ((cont _).comp (continuous_apply k))).aestronglyMeasurable)
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold stat
  rw [integral_map hm.aemeasurable
    (((continuous_apply j).mul (continuous_apply l)).aestronglyMeasurable)]
  simp only [empirical,div_mul_div_comm,Finset.sum_mul_sum]
  rw [integral_div, integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun k _ => hi i k))]
  simp_rw [integral_finset_sum _ (fun k _ => hi _ k)]
  rfl

theorem recover (Q : Measure (Vec n)) [IsProbabilityMeasure Q] (a : J → Vec n)
    (hN : 0 < N) (hme : ∀ j, mean P (a j) = mean Q (a j))
    (he : stat P a N = stat Q a N) (j l : J) :
    cross P (a j) (a l) = cross Q (a j) (a l) := by
  have h := moment P a N j l
  rw [he,moment,div_left_inj' (by positivity : (N:ℝ) * N ≠ 0)] at h
  have hsum (R : Measure (Vec n)) [IsProbabilityMeasure R] (v u : Vec n) :
      (∑ i : Fin N, ∑ k : Fin N, pair R v u i k) =
      (N:ℝ) * (cross R v u - mean R v * mean R u + N * (mean R v * mean R u)) := by
    have e (i k : Fin N) : pair R v u i k =
        (if k = i then cross R v u - mean R v * mean R u else 0) + mean R v * mean R u := by
      rw [pair_eq]
      split <;> ring
    simp [e,Finset.sum_add_distrib,mul_add]
  rw [hsum,hsum,hme,hme] at h
  exact (sub_left_inj.mp (add_right_cancel (mul_left_cancel₀
    (by positivity : (N:ℝ) ≠ 0) h))).symm

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] (M : Model Θ Ω m n)
def amplitude (p : ℝ) (D : Fin m → Vec n) (v : Vec n) :=
  ∏ i, (p * Real.exp (-(1^2/2) * (Direct.squares v D i : ℝ)) + (1-p))
theorem formula (θ : Θ) (v : Vec n) :
    mean (M.law θ) v = Real.exp (-(1^2/2) * ⟪v,M.cov θ v⟫) * amplitude (M.p θ) (M.D θ) v := by
  unfold mean wave
  rw [← integral_map (show Measurable (fun x => ⟪v,x⟫) from
    (continuous_const.inner continuous_id).measurable).aemeasurable
    Real.continuous_cos.aestronglyMeasurable, M.projection]
  have e := mixture_cosine (M.activation θ).1.le (M.activation θ).2.le
    (M.noiseVar θ v) (Direct.squares v (M.D θ)) 1
  simp only [one_mul,laplace_factorization] at e
  simpa [amplitude,Model.noiseVar] using e

def frequency (n : ℕ) {m q : ℕ} (c : ℝ) (t : Fin q → ℝ) (j : AnyRow.Index m q) :=
  Real.sqrt (2*c*((j.2.val+1 : ℕ) : ℝ)) • unitRow n (t j.1)
theorem features (c : ℝ) (t : Fin q → ℝ) :
    (fun j => wave (frequency n (m:=m) c t j)) = cosine (AnyRow.phase n c t) := by
  funext j x
  rw [wave,frequency,real_inner_smul_left]
  rfl

end Calibration.Empirical
