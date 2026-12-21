import Calibration.Full

/-! The canonical compact parameter class and a common space of latent coordinates.
The spectral construction uses nonnegative eigenvalues, including zeros. -/
noncomputable section
namespace Calibration.Concrete
open MeasureTheory ProbabilityTheory Set Directions Independent Targets Support
open scoped RealInnerProductSpace NNReal
variable {m n k : ℕ}

abbrev dim (n : ℕ) := Module.finrank ℝ (Vec n)
abbrev White (n : ℕ) := Fin (dim n) → ℝ
def white (n : ℕ) := Measure.pi (fun _ : Fin (dim n) => gaussianReal 0 1)
instance (n : ℕ) : IsProbabilityMeasure (white n) := by unfold white; infer_instance

theorem weighted (a : Fin (dim n) → ℝ) :
    (white n).map (fun w => ∑ i, a i * w i) =
      gaussianReal 0 ⟨∑ i, (a i)^2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ := by
  let X := fun i (w : White n) => a i * w i
  have hm : ∀ i, Measurable (X i) := fun i => measurable_const.mul (measurable_pi_apply i)
  have hi : iIndepFun X (white n) :=
    (Upper.product_independent (gaussianReal 0 1) (dim n)).comp
      (fun i x => a i * x) (fun _ => measurable_const.mul measurable_id)
  have hX (i) : (white n).map (X i) = gaussianReal 0 ⟨a i ^ 2, sq_nonneg _⟩ := by
    change (white n).map ((fun y => a i * y) ∘ (fun w => w i)) = _
    rw [← Measure.map_map (show Measurable (fun y : ℝ => a i * y) from measurable_const.mul measurable_id) (measurable_pi_apply i),
      white,Upper.product_eval,gaussianReal_map_const_mul,mul_zero,mul_one]
  apply Measure.ext_of_charFun
  funext t
  rw [char_sum Finset.univ hm hi, gaussian_char]
  simp_rw [hX,gaussian_char]
  simp only [NNReal.coe_mk]
  rw [Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]

theorem noise_exists (S : Vec n →L[ℝ] Vec n) (hs : ∀ x y, ⟪x,S y⟫ = ⟪y,S x⟫)
    (hp : ∀ x, 0 ≤ ⟪x,S x⟫) :
    ∃ f : White n → Vec n, Measurable f ∧ ∀ v, (white n).map (fun w => ⟪v,f w⟫) =
      gaussianReal 0 ⟨⟪v,S v⟫,hp v⟩ := by
  have h : S.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪S x,y⟫ = ⟪x,S y⟫
    rw [real_inner_comm y (S x), hs]
  let U := (h.eigenvectorBasis (n := dim n) rfl).repr
  let a := h.eigenvalues (n := dim n) rfl
  have ha (i : Fin (dim n)) : 0 ≤ a i := by
    apply eigenvalue_nonneg_of_nonneg (h.hasEigenvalue_eigenvalues rfl i)
    intro x
    rw [RCLike.re_to_real]
    exact hp x
  let f (w : White n) := U.symm ((WithLp.equiv 2 _).symm (fun i => Real.sqrt (a i) * w i))
  refine ⟨f, ?_, fun v => ?_⟩
  · apply Continuous.measurable
    apply U.symm.continuous.comp
    apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin (dim n) => ℝ)).comp
    apply continuous_pi
    intro i
    exact continuous_const.mul (continuous_apply i)
  let b (i) := U v i * Real.sqrt (a i)
  have hv : (fun w => ⟪v,f w⟫) = fun w => ∑ i, b i * w i := by
    funext w
    rw [← U.inner_map_map,show U (f w) = _ from U.apply_symm_apply _,inner_eq_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have he : ⟪v,S v⟫ = ∑ i, b i ^ 2 := by
    rw [← U.inner_map_map,inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoord : U (S v) i = a i * U v i := h.eigenvectorBasis_apply_self_apply rfl v i
    rw [hcoord,show b i = _ from rfl,mul_pow,Real.sq_sqrt (ha i)]
    ring
  rw [hv,weighted]
  exact congrArg (gaussianReal 0) (NNReal.eq_iff.mpr he.symm)

abbrev Ix (m : ℕ) := Fin m × Bool
abbrev Space (m n : ℕ) := (Ix m → ℝ) × White n
def marginal (p : ℝ) (j : Ix m) : Measure ℝ :=
  if j.2 then gaussianReal 0 1 else bernoulli p

theorem prob {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (j : Ix m) :
    IsProbabilityMeasure (marginal p j) := by
  unfold marginal
  split
  · infer_instance
  constructor
  simp [bernoulli, ← ENNReal.ofReal_add hp.1.le (sub_nonneg.mpr hp.2.le)]

def joint (m n : ℕ) (p : ℝ) : Measure (Space m n) :=
  (Measure.pi (@marginal m p)).prod (white n)

theorem product {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    IsProbabilityMeasure (joint m n p) ∧
    (∀ i : Ix m, (joint m n p).map (fun w => w.1 i) = marginal p i) ∧
    iIndepFun (fun (i : Ix m) (w : Space m n) => w.1 i) (joint m n p) ∧
    IndepFun Prod.snd Prod.fst (joint m n p) ∧ (joint m n p).map Prod.snd = white n := by
  letI : ∀ j : Ix m, IsProbabilityMeasure (marginal p j) := prob hp
  have hf : (joint m n p).map Prod.fst = Measure.pi (@marginal m p) := by
    simp [joint,Measure.map_fst_prod]
  have hg : (joint m n p).map Prod.snd = white n := by simp [joint,Measure.map_snd_prod]
  letI : IsProbabilityMeasure (joint m n p) := by unfold joint; infer_instance
  have he (i : Ix m) : (joint m n p).map (fun w => w.1 i) = marginal p i := by
    change (joint m n p).map ((fun w => w i) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst,hf]
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply i) hs]
    change Measure.pi (@marginal m p) (Function.eval i ⁻¹' s) = _
    rw [← Set.univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  refine ⟨inferInstance,he,?_,IndepFun.symm ?_,hg⟩
  · refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((measurable_pi_apply i).comp measurable_fst).aemeasurable)).mpr ?_
    change (joint m n p).map Prod.fst = Measure.pi (fun i => (joint m n p).map (fun w => w.1 i))
    simp_rw [he]
    exact hf
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hf, hg]
    exact Measure.map_id

structure Class (m n : ℕ) where
  hm : 2 ≤ m
  hn : 2 ≤ n
  g : ℝ
  G : ℝ
  hg : 0 < g
  hgG : g ≤ G
  P : Set ℝ
  S : Set (Vec n →L[ℝ] Vec n)
  pc : IsCompact P
  sc : IsCompact S
  pn : P.Nonempty
  sn : S.Nonempty
  activation : P ⊆ Ioo 0 1
  symmetric : ∀ A ∈ S, ∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫
  psd : ∀ A ∈ S, ∀ x, 0 ≤ ⟪x,A x⟫

namespace Class
variable (C : Class m n)
def dict : Set (Fin m → Vec n) := {D | ∀ i, ‖D i‖ ∈ Icc C.g C.G}
abbrev Param := (↥C.dict) × (↥C.P) × (↥C.S)

theorem compact : CompactSpace C.Param := by
  have h : IsCompact {x : Vec n | ‖x‖ ∈ Icc C.g C.G} := by
    apply (isCompact_closedBall (0 : Vec n) C.G).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
    intro x hx
    simpa using (show ‖x‖ ≤ C.G from hx.2)
  have hd : IsCompact C.dict := by
    simpa [dict,Set.pi] using (isCompact_univ_pi (fun _ : Fin m => h))
  letI := isCompact_iff_compactSpace.mp hd
  letI := isCompact_iff_compactSpace.mp C.pc
  letI := isCompact_iff_compactSpace.mp C.sc
  infer_instance

theorem inhabited : Nonempty C.Param := by
  obtain ⟨p,hp⟩ := C.pn
  obtain ⟨A,hA⟩ := C.sn
  refine ⟨⟨fun _ => Full.axis₁ C.hn C.g,fun i => ?_⟩,⟨p,hp⟩,⟨A,hA⟩⟩
  simp [Full.axis₁, norm_smul, abs_of_pos C.hg,C.hgG]

def bit (i : Fin m) (w : Space m n) := w.1 (i,false)
def amp (i : Fin m) (w : Space m n) := w.1 (i,true)
theorem coordinates : raw (@bit m n) amp = fun i w => w.1 i := by
  funext ⟨i,b⟩
  cases b <;> rfl

def model : Model C.Param (Space m n) m n := by
  let L := C.sc.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have h (θ : C.Param) := noise_exists θ.2.2.val
    (C.symmetric _ θ.2.2.property) (C.psd _ θ.2.2.property)
  choose f hf hg using h
  have pr (θ : C.Param) := product (m:=m) (n:=n) (C.activation θ.2.1.property)
  refine {
    hm := C.hm, hn := C.hn, g := C.g, G := C.G, Λ := L.choose, hg := C.hg
    D := fun θ => θ.1.val, p := fun θ => θ.2.1.val, cov := fun θ => θ.2.2.val
    gains := fun θ => θ.1.property
    activation := fun θ => C.activation θ.2.1.property
    symmetric := fun θ => C.symmetric _ θ.2.2.property
    psd := fun θ => C.psd _ θ.2.2.property
    bounded := fun θ => L.choose_spec _ θ.2.2.property
    dictionary_continuous := continuous_subtype_val.comp continuous_fst
    activation_continuous := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    covariance_continuous := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    P := fun θ => joint m n θ.2.1.val
    probability := fun θ => (pr θ).1
    B := fun _ => bit, Z := fun _ => amp, ε := fun θ => f θ ∘ Prod.snd
    mb := fun _ i => (measurable_pi_apply _).comp measurable_fst
    mz := fun _ i => (measurable_pi_apply _).comp measurable_fst
    me := fun θ => (hf θ).comp measurable_snd
    bern := fun θ i => (pr θ).2.1 (i,false)
    normal := fun θ i => (pr θ).2.1 (i,true)
    independent := fun θ => by rw [coordinates]; exact (pr θ).2.2.1
    independent_noise := fun θ => by
      rw [coordinates]
      exact (pr θ).2.2.2.1.comp (hf θ) measurable_id
    gaussian := fun θ v => ?_ }
  change (joint m n θ.2.1.val).map ((fun z => ⟪v,f θ z⟫) ∘ Prod.snd) = _
  rw [← Measure.map_map (show Measurable (fun z => ⟪v,f θ z⟫) from
    (show Continuous (fun y : Vec n => ⟪v,y⟫) from continuous_const.inner continuous_id).measurable.comp (hf θ)) measurable_snd,(pr θ).2.2.2.2]
  exact hg θ v

theorem unrestricted : Full.Unrestricted C.model :=
  fun θ D h => ⟨(⟨D,h⟩,θ.2),rfl,rfl,rfl⟩

theorem noise (h : ∃ A ∈ C.S, ∀ x, x ≠ 0 → 0 < ⟪x,A x⟫) :
    Full.PositiveNoise C.model := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨θ⟩ := C.inhabited
  exact ⟨(θ.1,θ.2.1,⟨A,hA⟩),ha⟩
end Class

theorem upper (C : Class (k+1) n) {c : ℝ} (hc : 0 < c) :
    let M := C.model
    let t := Paper.nodes (k+1) n
    (∃ H : ℝ, 0 ≤ H ∧ ∀ θ v, |M.p v - M.p θ| ≤
      H * dist (AnyRow.bank M c t θ) (AnyRow.bank M c t v)) ∧
    Bank.Holds M c t (fun θ => factorMultiset (M.D θ)) ∧
    Bank.Holds M c t (fun θ => rayMultiset (M.D θ)) ∧
    Bank.Holds M c t (fun θ => factorSet (M.D θ)) ∧
    Bank.Holds M c t (fun θ => raySet (M.D θ)) := by
  letI := C.inhabited
  letI := C.compact
  exact (Paper.upper C.model hc).2

/-- Level-independent cutoffs and point constants on the compact BG class. -/
theorem sharp_uniform (C : Class (k+1) n) (h : ∃ A ∈ C.S, ∀ x, x ≠ 0 → 0 < ⟪x,A x⟫) :
    let M := C.model
    let e := M.experiment zero_lt_one (positive_nodes _).1
    Guarantees.UniformSharp e (fun θ => factorMultiset (M.D θ)) ∧
    Guarantees.UniformSharp e (fun θ => rayMultiset (M.D θ)) ∧
    Guarantees.UniformSharp e (fun θ => factorSet (M.D θ)) ∧
    Guarantees.UniformSharp e (fun θ => raySet (M.D θ)) := by
    letI := C.inhabited
    letI := C.compact
    exact Full.sharp_uniform C.model C.unrestricted (C.noise h)

theorem sharp (C : Class (k+1) n) (h : ∃ A ∈ C.S, ∀ x, x ≠ 0 → 0 < ⟪x,A x⟫)
    {α : ℝ} (ha : 0 < α) (hb : α < 1/2) :
    let M := C.model
    Paper.RatesAndSizes M (fun θ => factorMultiset (M.D θ)) α ∧
    Paper.RatesAndSizes M (fun θ => rayMultiset (M.D θ)) α ∧
    Paper.RatesAndSizes M (fun θ => factorSet (M.D θ)) α ∧
    Paper.RatesAndSizes M (fun θ => raySet (M.D θ)) α := by
  letI := C.inhabited
  letI := C.compact
  exact Full.sharp C.model C.unrestricted (C.noise h) ha hb
end Calibration.Concrete
