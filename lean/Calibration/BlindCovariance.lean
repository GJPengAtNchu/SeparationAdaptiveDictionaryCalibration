import Calibration.Empirical

/-! Section 7.2. Covariance uniqueness in two dimensions and a concrete
higher-dimensional failure of population means to determine their sampling law. -/
noncomputable section
namespace Calibration.BlindCovariance
open MeasureTheory Directions Independent Hankel Empirical Concrete
open scoped RealInnerProductSpace
variable {n m q : ℕ} {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω]

theorem dim_two (M : Model Θ Ω m 2) {θ u : Θ} (hD : M.D θ = M.D u)
    (hp : M.p θ = M.p u) {c : ℝ} (hc : 0 < c)
    {t : Fin (4*m*(2-1)+1) → ℝ} (ht : Function.Injective t)
    (he : AnyRow.bank M c t θ = AnyRow.bank M c t u) :
    M.cov θ = M.cov u := by
  have mem (w : Θ) : entries (M.cov w) ∈ space 2 := by
    let a := entries (M.cov w)
    have h : a (0,1) = a (1,0) := by
      have e := M.symmetric w (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      simp only [EuclideanSpace.inner_single_left,map_one,one_mul] at e
      exact e
    let v : Vec (2*2-1) := (WithLp.equiv 2 _).symm ![a (0,0),a (0,1),a (1,1)]
    refine ⟨v,PiLp.ext ?_⟩
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact h
    · rfl
  have ho := (measured_iff M hD hp hc ht).mp he
  have z := (Submodule.mem_orthogonal _ _).mp ho _ ((space 2).sub_mem (mem θ) (mem u))
  have h := sub_eq_zero.mp (inner_self_eq_zero.mp z)
  apply ContinuousLinearMap.ext
  intro x
  have hx : (∑ i, x i • EuclideanSpace.single i (1:ℝ)) = x := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr x
  rw [← hx,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul]
  exact congrArg (x i • ·) (PiLp.ext fun j => congrArg (fun a : Factors 2 => a (j,i)) h)

abbrev Op (n : ℕ) := Vec n →L[ℝ] Vec n
def entry (i j : Fin n) : Op n :=
  (innerSL ℝ (EuclideanSpace.single j 1)).smulRight (EuclideanSpace.single i 1)
def delta (h : 3 ≤ n) : Op n :=
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let d : Fin n := ⟨2,by omega⟩
  entry a d + entry d a - (entry b b + entry b b)

theorem form (h : 3 ≤ n) (x y : Vec n) :
    ⟪x,delta h y⟫ = x ⟨0,by omega⟩ * y ⟨2,by omega⟩ +
    x ⟨2,by omega⟩ * y ⟨0,by omega⟩ - 2*x ⟨1,by omega⟩*y ⟨1,by omega⟩ := by
  simp only [delta,entry,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    inner_sub_right,inner_add_right,ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right,innerSL_apply,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial]
  ring

theorem mixed (h : 3 ≤ n) (t u : ℝ) :
    ⟪unitRow n t,delta h (unitRow n u)⟫ =
      ‖row n t‖⁻¹ * ‖row n u‖⁻¹ * (t-u)^2 := by
  rw [unitRow,unitRow,map_smul,real_inner_smul_left,real_inner_smul_right,form]
  change _ * (_ * (t^0*u^2+t^2*u^0-2*t^1*u^1)) = _
  ring

def base (h : 3 ≤ n) : Op n := (‖delta h‖+1) • ContinuousLinearMap.id ℝ _
def cov (h : 3 ≤ n) (a : ℝ) := base h + a • delta h
theorem sym (h : 3 ≤ n) (a : ℝ) (x y : Vec n) :
    ⟪x,cov h a y⟫ = ⟪y,cov h a x⟫ := by
  simp only [cov,base,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,inner_add_right,real_inner_smul_right,form,real_inner_comm x y]
  ring

theorem psd (h : 3 ≤ n) (a : ℝ) (ha : a ∈ Set.Icc (-1:ℝ) 1) (x : Vec n) :
    0 ≤ ⟪x,cov h a x⟫ := by
  have hu := (abs_real_inner_le_norm x (delta h x)).trans
    (mul_le_mul_of_nonneg_left ((delta h).le_opNorm x) (norm_nonneg x))
  have hx := (mul_le_mul_of_nonneg_right (abs_le.mpr ha)
    (abs_nonneg ⟪x,delta h x⟫)).trans (le_trans (le_of_eq (one_mul _)) hu)
  rw [← abs_mul] at hx
  simp only [cov,base,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  nlinarith [(abs_le.mp hx).1,sq_nonneg ‖x‖]

def family (hm : 2 ≤ m) (hn : 3 ≤ n) : Class m n where
  hm := hm
  hn := by omega
  g := 1
  G := 1
  hg := one_pos
  hgG := le_rfl
  P := {1/2}
  S := cov hn '' Set.Icc (-1:ℝ) 1
  pc := isCompact_singleton
  sc := isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  pn := Set.singleton_nonempty _
  sn := (Set.nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)).image _
  activation := by rintro _ rfl; constructor <;> norm_num
  symmetric := by rintro _ ⟨a,_,rfl⟩; exact sym hn a
  psd := by rintro _ ⟨a,ha,rfl⟩; exact psd hn a ha

def point (hm : 2 ≤ m) (hn : 3 ≤ n) (a : ℝ) (ha : a ∈ Set.Icc (-1:ℝ) 1) :
    (family hm hn).Param :=
  (⟨fun _ => Full.axis₁ (family hm hn).hn 1,fun i => by simp [Full.axis₁,family]⟩,
    ⟨1/2,rfl⟩,⟨cov hn a,a,ha,rfl⟩)

theorem midpoint {x y z : ℝ} (h : y+z=2*x) (hne : y ≠ z) :
    2 * Real.exp x < Real.exp y + Real.exp z := by
  have he : Real.exp (y/2) ≠ Real.exp (z/2) := by
    intro h'
    exact hne (by linarith [Real.exp_injective h'])
  have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  have d (a b : ℝ) : Real.exp (a/2) * Real.exp (b/2) = Real.exp ((a+b)/2) :=
    by rw [← Real.exp_add]; congr 1; ring
  rw [sub_sq,sq,sq, d, d, mul_assoc, d, h] at hh
  simp only [show ∀ r : ℝ, (r+r)/2=r from fun _ => by ring,
    show 2*x/2 = x by ring] at hh
  linarith

variable (hm : 2 ≤ m) (hn : 3 ≤ n)
abbrev familyPoint (hm : 2 ≤ m) (hn : 3 ≤ n) (a : Set.Icc (-1:ℝ) 1) :=
  point hm hn a.val a.property
abbrev center : Set.Icc (-1:ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
abbrev plus : Set.Icc (-1:ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
abbrev minus : Set.Icc (-1:ℝ) 1 := ⟨-1, by constructor <;> norm_num⟩
abbrev law (hm : 2 ≤ m) (hn : 3 ≤ n) (a : Set.Icc (-1:ℝ) 1) :=
  (family hm hn).model.law (familyPoint hm hn a)
theorem probability (a : Set.Icc (-1:ℝ) 1) : IsProbabilityMeasure (law hm hn a) := by
  let M := (family hm hn).model
  let θ := familyPoint hm hn a
  letI := M.probability θ
  exact isProbabilityMeasure_map (signal_measurable (M.source θ) (M.D θ)).aemeasurable

theorem response (a : Set.Icc (-1:ℝ) 1) (v : Vec n) :
    mean (law hm hn a) v = Real.exp (-(1^2/2) * (⟪v,base hn v⟫ + a.val * ⟪v,delta hn v⟫)) *
    amplitude (1/2) (fun _ : Fin m => Full.axis₁ (family hm hn).hn 1) v := by
  have e := formula (family hm hn).model (familyPoint hm hn a) v
  change _ = Real.exp (-(1^2/2) * ⟪v,cov hn a v⟫) * _ at e
  rw [cov,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,inner_add_right,
    real_inner_smul_right] at e
  exact e

theorem strict (v : Vec n) (hv : ⟪v,delta hn v⟫ ≠ 0) :
    2 * mean (law hm hn center) v < mean (law hm hn plus) v + mean (law hm hn minus) v := by
  rw [response,response,response,← mul_assoc,← add_mul]
  apply mul_lt_mul_of_pos_right
  · apply midpoint
    · simp only [center,plus,minus]; ring
    · simp only [plus,minus]
      intro h
      exact hv (by linarith)
  · unfold amplitude
    exact Finset.prod_pos fun i _ => add_pos (mul_pos (by norm_num) (Real.exp_pos _)) (by norm_num)

theorem invisible (a : Set.Icc (-1:ℝ) 1) (c : ℝ) (t : Fin q → ℝ) :
    AnyRow.bank (family hm hn).model c t (familyPoint hm hn a) =
    AnyRow.bank (family hm hn).model c t (familyPoint hm hn center) := by
  unfold AnyRow.bank
  rw [← features]
  funext j
  let v := frequency n c t j
  have z : ⟪v,delta hn v⟫ = 0 := by
    simp only [v,frequency,map_smul,real_inner_smul_left,real_inner_smul_right,mixed,
      sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
  change mean (law hm hn a) v = mean (law hm hn center) v
  rw [response,response,z,mul_zero,mul_zero]

/-- Two models with equal population features but different joint laws
of their empirical cosine vectors for every positive sample size. -/
theorem distinguish {c : ℝ} (hc : 0 < c) (t : Fin q → ℝ) (i j : Fin q)
    (ht : t i ≠ t j) :
    ∃ a : Set.Icc (-1:ℝ) 1, (a = plus ∨ a = minus) ∧
      AnyRow.bank (family hm hn).model c t (familyPoint hm hn a) =
        AnyRow.bank (family hm hn).model c t (familyPoint hm hn center) ∧
      ∀ N : ℕ, 0 < N →
        (samples (law hm hn a) N).map (Upper.empirical (Upper.cosine (AnyRow.phase n (m:=m) c t))) ≠
        (samples (law hm hn center) N).map
          (Upper.empirical (Upper.cosine (AnyRow.phase n (m:=m) c t))) := by
  letI h0 := probability hm hn center
  letI hpos := probability hm hn plus
  letI hneg := probability hm hn minus
  let k : Fin (2*2^m-1) := ⟨0,by have : 0 < 2^m := (by positivity); omega⟩
  let w := frequency n (m:=m) c t
  let x := w (i,k)
  let y := w (j,k)
  have hr (u : ℝ) : 0 < ‖row n u‖ := norm_pos_iff.mpr (row_ne (by omega) _)
  have e (r s : Fin q) : ⟪w (r,k),delta hn (w (s,k))⟫ =
      Real.sqrt (2*c*((k.val+1 : ℕ) : ℝ)) * (Real.sqrt (2*c*((k.val+1 : ℕ) : ℝ)) *
        (‖row n (t r)‖⁻¹ * ‖row n (t s)‖⁻¹ * (t r-t s)^2)) := by
    simp only [w,frequency,map_smul,real_inner_smul_left,real_inner_smul_right,mixed]
  have hu : ⟪x,delta hn y⟫ > 0 := by
    rw [e]
    have := hr (t i)
    have := hr (t j)
    have := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
    positivity
  have he : ⟪y,delta hn x⟫ = ⟪x,delta hn y⟫ := by rw [form,form]; ring
  have hx : ⟪x,delta hn x⟫ = 0 := by rw [e];simp
  have hy : ⟪y,delta hn y⟫ = 0 := by rw [e];simp
  have h₁ := strict hm hn (x+y) (by
    simp only [map_add,inner_add_left,inner_add_right,hx,hy,he];linarith)
  have h₂ := strict hm hn (x-y) (by
    simp only [map_sub,inner_sub_left,inner_sub_right,hx,hy,he];linarith)
  have hex : ∃ a, (a = plus ∨ a = minus) ∧
      cross (law hm hn a) x y ≠ cross (law hm hn center) x y := by
    by_cases hp : cross (law hm hn plus) x y = cross (law hm hn center) x y
    · refine ⟨minus,.inr rfl,fun hm' => ?_⟩
      rw [cross_eq,cross_eq] at hp hm'
      linarith
    · exact ⟨plus,.inl rfl,hp⟩
  obtain ⟨a,ha,hd⟩ := hex
  have hb := invisible hm hn a c t
  refine ⟨a,ha,hb,fun N hN h => hd ?_⟩
  unfold AnyRow.bank at hb
  rw [← features] at h hb
  letI ha' := probability hm hn a
  exact recover (law hm hn a) (law hm hn center) w hN (fun r => congrFun hb r) h (i,k) (j,k)
end Calibration.BlindCovariance
