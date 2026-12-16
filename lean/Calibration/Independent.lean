import Calibration.Guarantees

/-!
# From independent Bernoulli–Gaussian sources to projected mixtures

The data are generated on a probability space Ω. Each source consists of an
independent Bernoulli indicator and standard Gaussian amplitude. The source
products are independent across indices and the noise vector is independent
of their joint vector. These hypotheses suffice without any independence
among the projections onto distinct rows. The noise assumption specifies
its one-dimensional centered Gaussian laws along the bank, including
zero variances. Characteristic-function uniqueness identifies the entire
projected observation law.
-/

noncomputable section
namespace Calibration.Independent

open MeasureTheory ProbabilityTheory Calibration.Features Calibration.Directions
open scoped NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {m n : ℕ}

private def wave (t x : ℝ) := Complex.exp ((t : ℂ) * x * Complex.I)

private theorem wave_cont (t : ℝ) : Continuous (wave t) := by
  unfold wave
  fun_prop

private theorem wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := by
  simpa only [wave, Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (t*x)

private theorem wave_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (wave t) μ :=
  (integrable_const (1:ℝ)).mono' (wave_cont t).aestronglyMeasurable
    (ae_of_all μ fun x => (wave_norm t x).le)

theorem char_add {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y P) (t : ℝ) :
    charFun (P.map (fun w => X w + Y w)) t =
      charFun (P.map X) t * charFun (P.map Y) t := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp hi
  have hc : Continuous (fun z : ℝ × ℝ => wave t z.1 * wave t z.2) :=
    ((wave_cont t).comp continuous_fst).mul ((wave_cont t).comp continuous_snd)
  rw [charFun_apply_real, charFun_apply_real, charFun_apply_real]
  change (∫ x, wave t x ∂P.map (fun w => X w + Y w)) =
    (∫ x, wave t x ∂P.map X) * (∫ y, wave t y ∂P.map Y)
  rw [← integral_prod_mul, ← hmap,
    integral_map (hx.prodMk hy).aemeasurable hc.aestronglyMeasurable,
    integral_map (hx.add hy).aemeasurable (wave_cont t).aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by simp [wave, mul_add, add_mul, Complex.exp_add]

theorem char_sum {ι : Type*} (S : Finset ι) {X : ι → Ω → ℝ}
    (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (t : ℝ) :
    charFun (P.map (fun w => ∑ i ∈ S, X i w)) t = ∏ i ∈ S, charFun (P.map (X i)) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [Measure.map_const, charFun_apply_real, integral_dirac]
  | @insert i s his ih =>
    have h := hi.indepFun_finset_sum_of_not_mem hx his
    simp only [Finset.sum_insert his, Finset.prod_insert his]
    have he : (∑ j ∈ s, X j) = (fun w => ∑ j ∈ s, X j w) := by funext w; rw [Finset.sum_apply]
    rw [he] at h
    rw [char_add (hx i) (s.measurable_sum (fun i _ => hx i)) h.symm, ih]

theorem gaussian_char (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 v) t = ((Real.exp (-(t^2/2) * (v : ℝ))) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- A Bernoulli indicator encoded in real coordinates. -/
def bernoulli (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1-p) • Measure.dirac 0

theorem source_char {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {B G : Ω → ℝ}
    (hb : Measurable B) (hg : Measurable G)
    (hi : IndepFun B G P) (hB : P.map B = bernoulli p)
    (hG : P.map G = gaussianReal 0 1) (t : ℝ) :
    charFun (P.map (fun w => B w * G w)) t =
      ((p * Real.exp (-(t^2/2)) + (1-p) : ℝ) : ℂ) := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hb.aemeasurable hg.aemeasurable).mp hi
  let f := fun z : ℝ × ℝ => wave t (z.1 * z.2)
  have hc : Continuous f := (wave_cont t).comp (continuous_fst.mul continuous_snd)
  have hi' : Integrable f ((P.map B).prod (P.map G)) :=
    (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun x => (wave_norm t _).le)
  have he : charFun (P.map (fun w => B w * G w)) t =
      ∫ z, f z ∂(P.map B).prod (P.map G) := by
    rw [charFun_apply_real]
    change (∫ z, wave t z ∂P.map (fun w => B w * G w)) = _
    rw [← hmap, integral_map (hb.prodMk hg).aemeasurable hc.aestronglyMeasurable,
      integral_map (hb.mul hg).aemeasurable (wave_cont t).aestronglyMeasurable]
  rw [he, integral_prod f hi', hB, hG, bernoulli,
    integral_add_measure (integrable_dirac.smul_measure ENNReal.ofReal_ne_top)
      (integrable_dirac.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp')]
  have h1 : (∫ y, f (1,y) ∂gaussianReal 0 1) = charFun (gaussianReal 0 1) t := by
    simp only [f, one_mul, charFun_apply_real, wave]
  have h0 : (∫ y, f (0,y) ∂gaussianReal 0 1) = 1 := by simp [f, wave]
  rw [h1, h0, gaussian_char]
  simp [Complex.real_smul]

theorem mixture_char {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (d : ℝ≥0) (a : Fin m → ℝ≥0) (t : ℝ) :
    charFun (mixture p d a) t = (laplace p d a (t^2/2) : ℂ) := by
  rw [charFun_apply_real]
  change (∫ x, wave t x ∂mixture p d a) = _
  unfold mixture laplace
  rw [integral_finset_sum_measure (fun s _ =>
      (wave_integrable (gaussianReal 0 (variance d a s)) t).smul_measure ENNReal.ofReal_ne_top),
      Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (weight_nonneg hp hp' _), Complex.real_smul,
      Complex.ofReal_mul]
  congr 1
  rw [← gaussian_char, charFun_apply_real]
  rfl


/-- Independence is grouped by source. The only within-source factorization
used is the independence of B_i from G_i. -/
structure Sources (P : Measure Ω) (p : ℝ) (B G : Fin m → Ω → ℝ) (ε : Ω → Vec n) : Prop where
  prob_lo : 0 ≤ p
  prob_hi : p ≤ 1
  indicator_meas : ∀ i, Measurable (B i)
  amplitude_meas : ∀ i, Measurable (G i)
  noise_meas : Measurable ε
  indicator : ∀ i, P.map (B i) = bernoulli p
  amplitude : ∀ i, P.map (G i) = gaussianReal 0 1
  within : ∀ i, IndepFun (B i) (G i) P
  across : iIndepFun (fun i w => B i w * G i w) P
  noise : IndepFun ε (fun w i => B i w * G i w) P

/-- The generating dictionary in the ambient signal space. -/
def signal (D : Fin m → Vec n) (B G : Fin m → Ω → ℝ) (ε : Ω → Vec n) (w : Ω) :=
  ε w + ∑ i, (B i w * G i w) • D i

variable {B G : Fin m → Ω → ℝ} {ε : Ω → Vec n} {p : ℝ}

omit [IsProbabilityMeasure P] in
theorem signal_measurable (h : Sources P p B G ε) (D : Fin m → Vec n) :
    Measurable (signal D B G ε) :=
  h.noise_meas.add (Finset.univ.measurable_sum fun i _ =>
    ((h.indicator_meas i).mul (h.amplitude_meas i)).smul_const (D i))

/-- The characteristic function of the projected signal is the factorized
Laplace transform of its conditional variance. -/
theorem signal_char (h : Sources P p B G ε) (D : Fin m → Vec n)
    (v : Vec n) (d : ℝ≥0) (hd : P.map (fun w => ⟪v,ε w⟫) = gaussianReal 0 d) (t : ℝ) :
    charFun (P.map (fun w => ⟪v,signal D B G ε w⟫)) t =
      (laplace p d (Direct.squares v D) (t^2/2) : ℂ) := by
  let F := fun (i : Fin m) (x : ℝ) => ⟪v, D i⟫ * x
  let X := fun (i : Fin m) (w : Ω) => F i (B i w * G i w)
  let Y := fun w => ⟪v, ε w⟫
  have hF (i : Fin m) : Measurable (F i) := measurable_id.const_mul _
  have hX (i : Fin m) : Measurable (X i) :=
    (hF i).comp ((h.indicator_meas i).mul (h.amplitude_meas i))
  have hX' : iIndepFun X P := h.across.comp F hF
  have hv : Measurable (fun z : Vec n => ⟪v,z⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hy : Measurable Y := hv.comp h.noise_meas
  have hsum : Measurable (fun z : Fin m → ℝ => ∑ i, F i (z i)) :=
    Finset.univ.measurable_sum (fun i _ => (hF i).comp (measurable_pi_apply i))
  have hins : IndepFun Y (fun w => ∑ i, X i w) P := h.noise.comp hv hsum
  have hproj : (fun w => ⟪v, signal D B G ε w⟫) = fun w => Y w + ∑ i, X i w := by
    funext w
    rw [signal, inner_add_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, mul_comm]
  have hxchar (i : Fin m) : charFun (P.map (X i)) t =
      ((p * Real.exp (-(t^2/2) * (Direct.squares v D i:ℝ)) + (1-p) : ℝ) : ℂ) := by
    have hx : P.map (X i) = (P.map (fun w => B i w * G i w)).map (⟪v,D i⟫ * ·) :=
      (Measure.map_map (hF i) ((h.indicator_meas i).mul (h.amplitude_meas i))).symm
    rw [hx, charFun_map_mul, source_char h.prob_lo h.prob_hi
      (h.indicator_meas i) (h.amplitude_meas i) (h.within i) (h.indicator i) (h.amplitude i)]
    have he : -((⟪v,D i⟫ * t)^2 / 2) = -(t^2/2) * (Direct.squares v D i : ℝ) := by
      change _ = -(t^2/2) * ⟪v,D i⟫^2
      ring
    rw [he]
  have hyd : P.map Y = gaussianReal 0 d := hd
  rw [hproj, char_add hy (Finset.univ.measurable_sum (fun i _ => hX i)) hins, hyd,
    gaussian_char, char_sum Finset.univ hX hX', laplace_factorization,
    Complex.ofReal_mul, Complex.ofReal_prod]
  exact congrArg (fun z : ℂ => ((Real.exp (-(t^2/2) * (d:ℝ))) : ℂ) * z)
    (Finset.prod_congr rfl (fun i _ => hxchar i))

/-- Identification of the full scalar projection law, including singular noise. -/
theorem projection_mixture (h : Sources P p B G ε) (D : Fin m → Vec n)
    (v : Vec n) (d : ℝ≥0) (hd : P.map (fun w => ⟪v,ε w⟫) = gaussianReal 0 d) :
    (P.map (signal D B G ε)).map (fun y => ⟪v,y⟫) =
      mixture p d (Direct.squares v D) := by
  haveI := mixture_probability h.prob_lo h.prob_hi d (Direct.squares v D)
  have hv : Measurable (fun y : Vec n => ⟪v,y⟫) := (continuous_const.inner continuous_id).measurable
  rw [Measure.map_map hv
    (signal_measurable h D)]
  apply Measure.ext_of_charFun
  funext t
  exact (signal_char h D v d hd t).trans (mixture_char h.prob_lo h.prob_hi d _ t).symm

/-- Supply the model input of the direct-bank theorem simultaneously at all
rows. Each parameter may have its own probability measure. -/
theorem projected {Θ : Type*} (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (B G : Θ → Fin m → Ω → ℝ) (ε : Θ → Ω → Vec n)
    (D : Θ → Fin m → Vec n) (p : Θ → ℝ) (t : Direct.Row m n → ℝ)
    (d : Θ → Direct.Row m n → ℝ≥0)
    (h : ∀ θ, Sources (P θ) (p θ) (B θ) (G θ) (ε θ))
    (hd : ∀ θ r, (P θ).map (fun w => ⟪unitRow n (t r), ε θ w⟫) = gaussianReal 0 (d θ r)) :
    Direct.Projected (fun θ => (P θ).map (signal (D θ) (B θ) (G θ) (ε θ))) t D p d :=
  fun θ r => projection_mixture (h θ) (D θ) _ _ (hd θ r)

/-- The 2m scalar primitive variables, before forming the products. -/
def raw (B G : Fin m → Ω → ℝ) (j : Fin m × Bool) : Ω → ℝ :=
  if j.2 then G j.1 else B j.1

omit [IsProbabilityMeasure P] in
theorem pair_vs_rest (X : Fin m × Bool → Ω → ℝ)
    (h : iIndepFun X P) (hm : ∀ i, Measurable (X i)) {i : Fin m} {s : Finset (Fin m)}
    (hi : i ∉ s) :
    IndepFun (fun w => X (i,false) w * X (i,true) w)
      (fun w (j : s) => X (j.val,false) w * X (j.val,true) w) P := by
  let S : Finset (Fin m × Bool) := ({i} : Finset (Fin m)) ×ˢ Finset.univ
  let T : Finset (Fin m × Bool) := s ×ˢ Finset.univ
  have hs : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact hi ((Finset.mem_singleton.mp (Finset.mem_product.mp hj).1) ▸
      (Finset.mem_product.mp hj').1)
  let x := fun b : Bool => (⟨(i,b), by simp [S]⟩ : S)
  let y := fun (j : s) (b : Bool) =>
    (⟨(j.val,b), Finset.mem_product.mpr ⟨j.property, Finset.mem_univ _⟩⟩ : T)
  have hx : Measurable (fun z : S → ℝ => z (x false) * z (x true)) :=
    (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hy : Measurable (fun z : T → ℝ => fun j : s => z (y j false) * z (y j true)) :=
    measurable_pi_lambda _ fun _ => (measurable_pi_apply _).mul (measurable_pi_apply _)
  exact (h.indepFun_finset S T hs hm).comp hx hy

/-- Grouping independently sampled scalar variables into source products
preserves joint independence across the source indices. -/
theorem product_independence (X : Fin m × Bool → Ω → ℝ)
    (h : iIndepFun X P) (hm : ∀ i, Measurable (X i)) :
    iIndepFun (fun i w => X (i,false) w * X (i,true) w) P := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let Y := fun (j : Fin m) (w : Ω) => X (j,false) w * X (j,true) w
    let Z := fun (w : Ω) (j : s) => Y j w
    let A := ⋂ j : s, (fun z : s → ℝ => z j) ⁻¹' (sets j.val)
    have hA : MeasurableSet A :=
      MeasurableSet.iInter (fun j => (measurable_pi_apply j)
        (hsets j.val (Finset.mem_insert_of_mem j.property)))
    have hpre : Z ⁻¹' A = ⋂ j ∈ s, Y j ⁻¹' sets j := by
      ext w
      simp only [A, Z, Set.mem_preimage, Set.mem_iInter, Subtype.forall]
    have hp : IndepFun (Y i) Z P := pair_vs_rest X h hm hi
    have he := hp.measure_inter_preimage_eq_mul (sets i) A
      (hsets i (Finset.mem_insert_self _ _)) hA
    rw [hpre, ih (fun j hj => hsets j (Finset.mem_insert_of_mem hj))] at he
    rw [Finset.prod_insert hi]
    simpa only [Finset.mem_insert, Set.iInter_or, Set.iInter_iInter_eq_left,
      Set.iInter_inter_distrib, Y] using he

omit [IsProbabilityMeasure P] in
private theorem raw_measurable
    (hb : ∀ i, Measurable (B i)) (hg : ∀ i, Measurable (G i)) :
    ∀ j, Measurable (raw B G j) := by
  rintro ⟨i,b⟩
  cases b
  · exact hb i
  · exact hg i

/-- Primitive source assumptions. Scalar indicators and amplitudes are jointly
independent. The noise vector is independent of the full primitive vector. -/
theorem sources_of_mutual (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : ∀ i, Measurable (B i)) (hg : ∀ i, Measurable (G i))
    (he : Measurable ε)
    (hB : ∀ i, P.map (B i) = bernoulli p) (hG : ∀ i, P.map (G i) = gaussianReal 0 1)
    (hi : iIndepFun (raw B G) P) (hn : IndepFun ε (fun w j => raw B G j w) P) :
    Sources P p B G ε := by
  refine ⟨hp,hp',hb,hg,he,hB,hG,?_,product_independence _ hi (raw_measurable hb hg),?_⟩
  · intro i
    exact hi.indepFun (show (i,false) ≠ (i,true) by simp)
  · have hm : Measurable (fun z : Fin m × Bool → ℝ => fun i => z (i,false) * z (i,true)) :=
      measurable_pi_lambda _ fun _ => (measurable_pi_apply _).mul (measurable_pi_apply _)
    exact hn.comp measurable_id hm

/-- A family of observation laws under the assumptions of Section 2. Centered
Gaussian noise is specified by the law of every real linear projection. -/
structure Model (Θ Ω : Type*) [TopologicalSpace Θ] [MeasurableSpace Ω] (m n : ℕ) where
  hm : 2 ≤ m
  hn : 2 ≤ n
  g : ℝ
  G : ℝ
  Λ : ℝ
  hg : 0 < g
  D : Θ → Fin m → Vec n
  p : Θ → ℝ
  cov : Θ → Vec n →L[ℝ] Vec n
  gains : ∀ θ i, ‖D θ i‖ ∈ Set.Icc g G
  activation : ∀ θ, p θ ∈ Set.Ioo (0:ℝ) 1
  symmetric : ∀ θ x y, ⟪x,cov θ y⟫ = ⟪y,cov θ x⟫
  psd : ∀ θ v, 0 ≤ ⟪v,cov θ v⟫
  bounded : ∀ θ, ‖cov θ‖ ≤ Λ
  dictionary_continuous : Continuous D
  activation_continuous : Continuous p
  covariance_continuous : Continuous cov
  P : Θ → Measure Ω
  probability : ∀ θ, IsProbabilityMeasure (P θ)
  B : Θ → Fin m → Ω → ℝ
  Z : Θ → Fin m → Ω → ℝ
  ε : Θ → Ω → Vec n
  mb : ∀ θ i, Measurable (B θ i)
  mz : ∀ θ i, Measurable (Z θ i)
  me : ∀ θ, Measurable (ε θ)
  bern : ∀ θ i, (P θ).map (B θ i) = bernoulli (p θ)
  normal : ∀ θ i, (P θ).map (Z θ i) = gaussianReal 0 1
  independent : ∀ θ, iIndepFun (raw (B θ) (Z θ)) (P θ)
  independent_noise : ∀ θ, IndepFun (ε θ) (fun w j => raw (B θ) (Z θ) j w) (P θ)
  gaussian : ∀ θ v, (P θ).map (fun w => ⟪v,ε θ w⟫) =
    gaussianReal 0 ⟨⟪v,cov θ v⟫, psd θ v⟩

namespace Model

variable {Θ : Type*} [TopologicalSpace Θ] (M : Model Θ Ω m n)

def law (θ : Θ) := (M.P θ).map (signal (M.D θ) (M.B θ) (M.Z θ) (M.ε θ))
def noiseVar (θ : Θ) (v : Vec n) : ℝ≥0 := ⟨⟪v,M.cov θ v⟫, M.psd θ v⟩

theorem source (θ : Θ) : Sources (M.P θ) (M.p θ) (M.B θ) (M.Z θ) (M.ε θ) := by
  letI := M.probability θ
  exact sources_of_mutual (M.activation θ).1.le (M.activation θ).2.le
    (M.mb θ) (M.mz θ) (M.me θ) (M.bern θ) (M.normal θ)
    (M.independent θ) (M.independent_noise θ)

theorem row_bound (θ : Θ) (v : Vec n) (hv : ‖v‖ = 1) : (M.noiseVar θ v : ℝ) ≤ M.Λ := by
  calc
    _ ≤ |⟪v,M.cov θ v⟫| := le_abs_self _
    _ ≤ ‖v‖ * ‖M.cov θ v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖M.cov θ‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((M.cov θ).le_opNorm v) (norm_nonneg _)
    _ ≤ _ := by simpa [hv] using M.bounded θ

theorem projection (θ : Θ) (v : Vec n) :
    (M.law θ).map (fun y => ⟪v,y⟫) =
      mixture (M.p θ) (M.noiseVar θ v) (Direct.squares v (M.D θ)) := by
  letI := M.probability θ
  exact projection_mixture (M.source θ) (M.D θ) v (M.noiseVar θ v) (M.gaussian θ v)

/-- The statistical experiment consumed by the upper-bound and identification
results, derived from the ambient independent-source model. -/
def experiment {c : ℝ} {t : Direct.Row m n → ℝ} (hc : 0 < c) (ht : Function.Injective t) :
    Guarantees.Experiment Θ m n where
  hm := M.hm
  hn := M.hn
  g := M.g
  G := M.G
  Λ := M.Λ
  c := c
  hg := M.hg
  hc := hc
  t := t
  distinct := ht
  D := M.D
  p := M.p
  d := fun θ r => M.noiseVar θ (unitRow n (t r))
  law := M.law
  probability := fun θ => by
    letI := M.probability θ
    exact isProbabilityMeasure_map (signal_measurable (M.source θ) (M.D θ)).aemeasurable
  gains := M.gains
  activation := M.activation
  noise := fun θ r => M.row_bound θ _ (norm_unitRow (by have := M.hn; omega) (t r))
  dictionary_continuous := M.dictionary_continuous
  activation_continuous := M.activation_continuous
  noise_continuous := fun r =>
    continuous_const.inner (M.covariance_continuous.clm_apply continuous_const)
  marginals := fun θ r => M.projection θ (unitRow n (t r))

variable [NeZero m] [Nonempty Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
open Calibration.Guarantees Calibration.Targets Calibration.Support

/-- All four upper guarantees from the independent primitive variables. -/
theorem upper {c : ℝ} {t : Direct.Row m n → ℝ} (hc : 0 < c) (ht : Function.Injective t) :
    Holds (M.experiment hc ht) (fun θ => factorMultiset (M.D θ)) ∧
    Holds (M.experiment hc ht) (fun θ => rayMultiset (M.D θ)) ∧
    Holds (M.experiment hc ht) (fun θ => factorSet (M.D θ)) ∧
    Holds (M.experiment hc ht) (fun θ => raySet (M.D θ)) :=
  all_four (M.experiment hc ht)


/-- A common observation law identifies the unknown covariance as well.
Here all projection directions are available. The product of the known
source factors is strictly positive, so it can be cancelled at frequency one. -/
theorem identification {θ u : Θ} (he : M.law θ = M.law u) :
    M.p θ = M.p u ∧ M.cov θ = M.cov u ∧
      ∃ π : Equiv.Perm (Fin m), ∀ i, M.D θ i = M.D u (π i) ∨ M.D θ i = -M.D u (π i) := by
  let t := fun i : Direct.Row m n => (i.val:ℝ)+1
  have ht : Function.Injective t := (positive_nodes _).1
  have hi : M.p θ = M.p u ∧
      ∃ π : Equiv.Perm (Fin m), ∀ i, M.D θ i = M.D u (π i) ∨ M.D θ i = -M.D u (π i) :=
    law_identification (M.experiment zero_lt_one ht) (θ := θ) (u := u) he
  obtain ⟨hp,π,hπ⟩ := hi
  refine ⟨hp,?_,π,hπ⟩
  have hq (v : Vec n) : ⟪v,M.cov θ v⟫ = ⟪v,M.cov u v⟫ := by
    have hμ := M.projection θ v
    rw [he, M.projection u v] at hμ
    have hc := congrArg (fun ν : Measure ℝ => charFun ν 1) hμ
    dsimp only at hc
    rw [mixture_char (M.activation u).1.le (M.activation u).2.le,
      mixture_char (M.activation θ).1.le (M.activation θ).2.le,
      laplace_factorization, laplace_factorization, hp] at hc
    let f := fun (x : Θ) (i : Fin m) =>
      M.p u * Real.exp (-(1^2/2) * (Direct.squares v (M.D x) i:ℝ)) + (1-M.p u)
    have heq : (∏ i, f θ i) = ∏ i, f u i := by
      rw [← Equiv.prod_comp π (f u)]
      apply Finset.prod_congr rfl
      intro i _
      rcases hπ i with hz | hz <;> simp [f, Direct.squares, hz, inner_neg_right]
    have hpos : 0 < ∏ i, f u i := Finset.prod_pos fun i _ =>
      add_pos (mul_pos (M.activation u).1 (Real.exp_pos _)) (sub_pos.mpr (M.activation u).2)
    have hc' := Complex.ofReal_injective hc
    change Real.exp (-(1^2/2) * ⟪v,M.cov u v⟫) * (∏ i, f u i) =
      Real.exp (-(1^2/2) * ⟪v,M.cov θ v⟫) * (∏ i, f θ i) at hc'
    rw [heq] at hc'
    have hlin := Real.exp_injective (mul_right_cancel₀ hpos.ne' hc')
    linarith
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  have hz := hq (x+y)
  simp only [map_add, inner_add_left, inner_add_right] at hz
  linarith [hq x,hq y,M.symmetric θ x y,M.symmetric u x y]

end Model
end Calibration.Independent
