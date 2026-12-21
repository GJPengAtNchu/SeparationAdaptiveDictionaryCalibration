import Calibration.Full
import Calibration.PairBound

/-! Positive-definite covariance comparison and finite Pearson divergence.
The precision estimate uses a completed square and permits noncommuting matrices. -/
noncomputable section
namespace Calibration.FiniteRatio
open MeasureTheory Directions Independent Spectral
open scoped RealInnerProductSpace
variable {n m : ℕ}
abbrev Op (n : ℕ) := Vec n →L[ℝ] Vec n
structure PD (A : Op n) : Prop where
  sym : ∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫
  pos : ∀ x, x ≠ 0 → 0 < ⟪x,A x⟫

variable {A B : Op n}
theorem PD.inv (h : PD A) : A.IsInvertible := by
  have hi : Function.Injective A.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    by_contra hn
    have hp := h.pos x hn
    change A x = 0 at hx
    rw [hx,inner_zero_right] at hp
    exact lt_irrefl _ hp
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv,rfl⟩

theorem PD.cancel (h : PD A) (x : Vec n) : A (A.inverse x) = x :=
  (h.inv.inverse_apply_eq.mp rfl).symm

theorem PD.nonzero (h : PD A) (x : Vec n) (hx : x ≠ 0) : A.inverse x ≠ 0 := by
  intro he
  exact hx ((h.cancel x).symm.trans ((congrArg A he).trans (map_zero A)))

theorem PD.dual (h : PD A) : PD A.inverse := by
  constructor
  · intro x y
    have e := h.sym (A.inverse x) (A.inverse y)
    rw [h.cancel,h.cancel,real_inner_comm y,real_inner_comm x] at e
    exact e.symm
  · intro x hx
    have e := h.pos _ (h.nonzero x hx)
    rwa [h.cancel,real_inner_comm x] at e

theorem PD.twice (h : PD A) : A.inverse.inverse = A := by
  obtain ⟨e,rfl⟩ := h.inv
  rw [ContinuousLinearMap.inverse_equiv,ContinuousLinearMap.inverse_equiv]
  rfl

def precision (A B : Op n) := A.inverse + A.inverse - B.inverse
theorem precision_pd (ha : PD A) (hb : PD B)
    (hab : ∀ y, y ≠ 0 → ⟪y,A y⟫ < 2 * ⟪y,B y⟫) : PD (precision A B) := by
  constructor
  · intro x y
    simp only [precision,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      inner_sub_right,inner_add_right,ha.dual.sym x y,hb.dual.sym x y]
  intro x hx
  let y := B.inverse x
  have h := hab y (hb.nonzero x hx)
  rw [show B y = x from hb.cancel x,real_inner_comm x y] at h
  let z := A.inverse x + A.inverse x - y
  have hz : 0 ≤ ⟪z,A z⟫ := by
    by_cases e : z = 0
    · simp [e]
    exact (ha.pos _ e).le
  have he := ha.sym (A.inverse x) y
  rw [ha.cancel,real_inner_comm x y] at he
  dsimp only [z] at hz
  rw [map_sub,map_add,ha.cancel] at hz
  simp only [inner_sub_left,inner_add_left,inner_sub_right,inner_add_right,
    he,real_inner_comm x (A.inverse x),real_inner_comm x y] at hz
  change 0 < ⟪x,A.inverse x + A.inverse x - y⟫
  rw [inner_sub_right,inner_add_right]
  linarith

def scale (A : Op n) := 1 / Real.sqrt ((2 * Real.pi) ^ dimN * A.det)
  where dimN := Module.finrank ℝ (Vec n)
theorem PD.scale_pos (ha : PD A) : 0 < scale A := by
  have h := Factor.det_pos _ ha.sym ha.pos
  unfold scale
  positivity
theorem PD.density_pos (ha : PD A) (x : Vec n) : 0 < gaussian A x :=
  mul_pos ha.scale_pos (Real.exp_pos _)

theorem ratio_integrable (ha : PD A) (hb : PD B)
    (hab : ∀ y, y ≠ 0 → ⟪y,A y⟫ < 2 * ⟪y,B y⟫) :
    Integrable (fun z => gaussian A z ^ 2 / gaussian B z) := by
  let C := precision A B
  have hc : PD C := precision_pd ha hb hab
  have hi := (Gaussian.char _ hc.dual.sym hc.dual.pos).2.2.1
  apply (hi.const_mul (scale A ^ 2 / scale B / scale C.inverse)).congr
  refine ae_of_all _ fun z => ?_
  change _ * (scale C.inverse * Real.exp (-⟪z,C.inverse.inverse z⟫/2)) =
    (scale A * Real.exp (-⟪z,A.inverse z⟫/2)) ^ 2 /
    (scale B * Real.exp (-⟪z,B.inverse z⟫/2))
  rw [hc.twice, ← mul_assoc,div_mul_cancel₀ _ hc.dual.scale_pos.ne',
    mul_pow,mul_div_mul_comm, ← Real.exp_nat_mul,← Real.exp_sub]
  congr 2
  simp only [C,precision,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    inner_sub_right,inner_add_right]
  push_cast
  ring

theorem tangent {v : ℝ} (hv : 0 < v) (u t : ℝ) :
    2*t*u - t^2*v ≤ u^2/v := by
  rw [le_div_iff₀ hv]
  nlinarith [sq_nonneg (u-t*v)]

theorem mixture_integrable {ι : Type} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (A B : ι → Op n)
    (ha : ∀ i, PD (A i)) (hb : ∀ i, PD (B i))
    (hab : ∀ i y, y ≠ 0 → ⟪y,A i y⟫ < 2 * ⟪y,B i y⟫) :
    let f := fun z => ∑ i, w i * gaussian (A i) z
    let g := fun z => ∑ i, w i * gaussian (B i) z
    Integrable (fun z => (f z - g z)^2 / g z) := by
  intro f g
  have hc (C : ι → Op n) : Continuous (fun z => ∑ i, w i * gaussian (C i) z) :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (Gaussian.continuous_density _)
  have hpos (C : ι → Op n) (hp : ∀ i, PD (C i)) (z : Vec n) :
      0 < ∑ i, w i * gaussian (C i) z :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) ((hp i).density_pos z)) Finset.univ_nonempty
  have hi : Integrable (fun z => ∑ i, w i * (gaussian (A i) z ^ 2 / gaussian (B i) z)) :=
    integrable_finset_sum _ fun i _ => (ratio_integrable (ha i) (hb i) (hab i)).const_mul _
  have hg : Integrable g := integrable_finset_sum _ fun i _ =>
    (Gaussian.char _ (hb i).sym (hb i).pos).2.2.1.const_mul _
  apply (hi.add hg).mono' ((((hc A).measurable.sub (hc B).measurable).pow_const 2).div
    (hc B).measurable).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  have hg' : 0 < g z := hpos B hb z
  have hf' : 0 < f z := hpos A ha z
  let t := f z / g z
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (tangent ((hb i).density_pos z) (gaussian (A i) z) t) (hw i).le)
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (w _) (2*t),
    mul_left_comm (w _) (t^2),← Finset.mul_sum] at e
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hg'.le)]
  apply le_trans _ (add_le_add e (le_refl (g z)))
  change (f z - g z)^2 / g z ≤ 2*t*f z - t^2*g z + g z
  rw [div_le_iff₀ hg']
  have ht : t * g z = f z := div_mul_cancel₀ _ hg'.ne'
  nlinarith only [mul_pos hf' hg', congrArg (fun x : ℝ => (f z - x)^2) ht]

theorem matched_frobenius {r : ℝ} (hr : 0 ≤ r) {D E : Fin m → Vec n}
    (hd : ∀ i, dist (factor (D i)) (factor (E i)) ≤ r) (s : Finset (Fin m)) :
    ‖∑ i ∈ s, (factor (D i) - factor (E i))‖ ≤ (m : ℝ) * r := by
  apply le_trans (norm_sum_le _ _)
  apply le_trans (Finset.sum_le_sum (fun i _ => (dist_eq_norm (factor (D i)) (factor (E i)) ▸ hd i :
    ‖factor (D i) - factor (E i)‖ ≤ r)))
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hr
  exact_mod_cast (show s.card ≤ m by simpa using Finset.card_le_univ s)

theorem compare (S : Op n) {b r : ℝ} (hnoise : ∀ x, b * ‖x‖^2 ≤ ⟪x,S x⟫)
    (hr : 0 ≤ r) (hsmall : (m : ℝ) * r < b) {D E : Fin m → Vec n}
    (hd : ∀ i, dist (factor (D i)) (factor (E i)) ≤ r)
    (s : Finset (Fin m)) (x : Vec n) (hx : x ≠ 0) :
    ⟪x,covariance S D s x⟫ < 2 * ⟪x,covariance S E s x⟫ := by
  let F := ∑ i ∈ s, (factor (D i) - factor (E i))
  have hu := (real_inner_le_norm (factor x) F).trans_lt
    (mul_lt_mul_of_pos_left ((matched_frobenius hr hd s).trans_lt hsmall)
      (by rw [factor_norm]; exact pow_pos (norm_pos_iff.mpr hx) _))
  simp only [F,inner_sum,inner_sub_right,factor_inner,factor_norm,Finset.sum_sub_distrib] at hu
  rw [covariance_form,covariance_form]
  linarith only [hu,hnoise x,Finset.sum_nonneg (s:=s) (fun i _ => sq_nonneg ⟪x,E i⟫)]

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] (M : Model Θ Ω m n)
def mix (p : ℝ) (S : Op n) (D : Fin m → Vec n) (z : Vec n) :=
  ∑ s : Finset (Fin m), weight p s * gaussian (covariance S D s) z

theorem weights {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : Finset (Fin m)) :
    0 < weight p s := mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)

theorem reindex (p : ℝ) (S : Op n) (D : Fin m → Vec n) (σ : Equiv.Perm (Fin m)) :
    mix p S (D ∘ σ) = mix p S D := by
  funext z
  unfold mix
  rw [← Equiv.sum_comp σ.finsetCongr
    (fun s => weight p s * gaussian (covariance S D s) z)]
  simp only [Equiv.finsetCongr_apply, Finset.card_map,weight,covariance, Finset.sum_map,
    Equiv.coe_toEmbedding,Function.comp_apply]

theorem density (θ : Θ) (hs : PD (M.cov θ)) :
    Likelihood.Density ((M.law θ).map (MeasurableEquiv.refl (Vec n)))
      (mix (M.p θ) (M.cov θ) (M.D θ)) := by
  constructor
  · intro z
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro s _
    have hc : PD (covariance (M.cov θ) (M.D θ) s) :=
      ⟨Full.cov_symm _ hs.sym _ _,Full.cov_pos _ hs.pos _ _⟩
    exact mul_pos (weights (M.activation θ) s) (hc.density_pos z)
  · exact (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (Gaussian.continuous_density _)).measurable
  · exact Mixture.density M θ (ContinuousLinearEquiv.refl ℝ (Vec n))
      (ContinuousLinearMap.id ℝ _) _ (fun t y => real_inner_comm _ _)
      hs.sym hs.pos (fun _ => rfl)

open Targets
theorem finite [NeZero m] (θ u : Θ) (hp : M.p θ = M.p u) (hs : M.cov θ = M.cov u)
    {b : ℝ} (hnoise : ∀ x, b * ‖x‖^2 ≤ ⟪x,M.cov θ x⟫)
    (hsmall : (m : ℝ) * dist (factorMultiset (M.D θ)) (factorMultiset (M.D u)) < b) :
    PairBound.FinitePearson (M.law θ) (M.law u) := by
  have h : PD (M.cov θ) := by
    refine ⟨M.symmetric θ, fun x hx => lt_of_lt_of_le ?_ (hnoise x)⟩
    have hb : 0 < b := lt_of_le_of_lt (mul_nonneg (by positivity) dist_nonneg) hsmall
    exact mul_pos hb (pow_pos (norm_pos_iff.mpr hx) 2)
  have h' := density M u (hs ▸ h)
  letI prob (a : Θ) : IsProbabilityMeasure (M.law a) := by
    letI := M.probability a
    exact isProbabilityMeasure_map (signal_measurable (M.source a) (M.D a)).aemeasurable
  obtain ⟨σ,hσ⟩ := Metrics.optimal (fun i j => dist (factor (M.D θ i)) (factor (M.D u j)))
  rw [← hp,← hs,← reindex _ _ _ σ] at h'
  have hpd (D : Fin m → Vec n) (s : Finset (Fin m)) : PD (covariance (M.cov θ) D s) :=
    ⟨Full.cov_symm _ h.sym _ _, Full.cov_pos _ h.pos _ _⟩
  refine PairBound.of_density _ (density M θ h) h' ?_
  apply mixture_integrable _ (weights (M.activation θ)) _ _ (hpd (M.D θ)) (hpd (M.D u ∘ σ))
  apply compare _ hnoise dist_nonneg hsmall
  rw [factorMultiset,factorMultiset,multiset_dist]
  exact hσ

theorem both [NeZero m] (θ u : Θ) (hp : M.p θ = M.p u) (hs : M.cov θ = M.cov u)
    {b : ℝ} (hnoise : ∀ x, b * ‖x‖^2 ≤ ⟪x,M.cov θ x⟫)
    (hsmall : (m : ℝ) * dist (factorMultiset (M.D θ)) (factorMultiset (M.D u)) < b) :
    PairBound.FinitePearson (M.law θ) (M.law u) ∧
    PairBound.FinitePearson (M.law u) (M.law θ) :=
  ⟨finite M θ u hp hs hnoise hsmall,finite M u θ hp.symm hs.symm
    (by rw [← hs]; exact hnoise) (by rw [dist_comm]; exact hsmall)⟩

theorem comparison_iff (ha : PD A) (hb : PD B) :
    (∀ y, y ≠ 0 → ⟪y,A y⟫ < 2 * ⟪y,B y⟫) ↔ PD (precision A B) := by
  refine ⟨precision_pd ha hb,fun h => ?_⟩
  have h' := precision_pd hb.dual ha.dual (by
    intro y hy
    have e := h.pos y hy
    simp only [precision,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      inner_sub_right,inner_add_right] at e
    linarith)
  intro y hy
  have e := h'.pos y hy
  simp only [precision,ha.twice,hb.twice,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,inner_sub_right,inner_add_right] at e
  linarith

/-- Quadratic forms for 0.5 I, I and the correlated design, respectively. -/
def StudyNoise (S : Op 2) : Prop :=
  ∀ x : Vec 2, ⟪x,S x⟫ = 0.5 * ‖x‖^2 ∨ ⟪x,S x⟫ = ‖x‖^2 ∨
    ⟪x,S x⟫ = 0.5 * ‖x‖^2 + 0.4 * x 0 * x 1

theorem study_floor (S : Op 2) (h : StudyNoise S) (x : Vec 2) :
    0.30 * ‖x‖^2 ≤ ⟪x,S x⟫ := by
  rcases h x with he | he | he
  · nlinarith [sq_nonneg ‖x‖]
  · nlinarith [sq_nonneg ‖x‖]
  · rw [he,← real_inner_self_eq_norm_sq,inner_eq_sum,Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0+x 1)]

theorem study [NeZero m] (M : Model Θ Ω m 2) (θ u : Θ) (hp : M.p θ = M.p u)
    (hs : M.cov θ = M.cov u) (hn : StudyNoise (M.cov θ))
    (hd : (m : ℝ) * dist (factorMultiset (M.D θ)) (factorMultiset (M.D u)) < 0.30) :
    PairBound.FinitePearson (M.law θ) (M.law u) ∧
    PairBound.FinitePearson (M.law u) (M.law θ) :=
  both M θ u hp hs (study_floor _ hn) hd


theorem div_pos {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : PairBound.FinitePearson P Q) (hne : P ≠ Q) : 0 < Pearson.div P Q := by
  by_contra! hzero
  have ht := PairBound.tv_bound 1 h
  rw [Nat.cast_one,one_mul] at ht
  apply hne
  ext s hs
  let f : (Fin 1 → Ω) → Ω := fun w => w 0
  have hm : Measurable f := measurable_pi_apply _
  have he := Testing.event_le_tv (P:=Measure.pi (fun _ : Fin 1 => P))
    (Q:=Measure.pi (fun _ : Fin 1 => Q)) (hm hs)
  have l (R : Measure Ω) [IsProbabilityMeasure R] :
      (Measure.pi (fun _ : Fin 1 => R)).real (f ⁻¹' s) = R.real s := by
    simp only [measureReal_def]
    rw [← Measure.map_apply hm hs,show (Measure.pi (fun _ : Fin 1 => R)).map f = R from
      Upper.product_eval R 0]
  rw [l,l] at he
  have h₁ : P.real s = Q.real s := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    have h₂ := sq_nonneg (Testing.tv (Measure.pi (fun _ : Fin 1 => P))
      (Measure.pi (fun _ : Fin 1 => Q)))
    nlinarith [abs_nonneg (P.real s - Q.real s)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h₁

theorem study_positive [NeZero m] [Nonempty Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model Θ Ω m 2) (θ u : Θ) (hp : M.p θ = M.p u)
    (hs : M.cov θ = M.cov u) (hn : StudyNoise (M.cov θ))
    (hd : (m : ℝ) * dist (factorMultiset (M.D θ)) (factorMultiset (M.D u)) < 0.30)
    (hsep : 0 < dist (factorMultiset (M.D θ)) (factorMultiset (M.D u))) :
    PairBound.FinitePearson (M.law θ) (M.law u) ∧ 0 < Pearson.div (M.law θ) (M.law u) ∧
    PairBound.FinitePearson (M.law u) (M.law θ) ∧ 0 < Pearson.div (M.law u) (M.law θ) := by
  have hdif : M.law θ ≠ M.law u := by
    intro he
    exact (dist_pos.mp hsep) ((factor_multiset_eq_iff M.hg
      (fun i => (M.gains θ i).1) (fun i => (M.gains u i).1)).mpr (M.identification he).2.2)
  letI prob (a : Θ) : IsProbabilityMeasure (M.law a) := by
    letI := M.probability a
    exact isProbabilityMeasure_map (signal_measurable (M.source a) (M.D a)).aemeasurable
  obtain ⟨hf,hr⟩ := study M θ u hp hs hn hd
  exact ⟨hf,div_pos hf hdif,hr,div_pos hr hdif.symm⟩
end Calibration.FiniteRatio
