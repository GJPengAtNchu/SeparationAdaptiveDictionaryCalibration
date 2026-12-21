import Calibration.Empirical
import Calibration.Examples

/-! The two-sensor example and ordinary symmetric splitting. The comparison
is along a fixed path and at a fixed frequency, without numerical slope fits. -/
noncomputable section
namespace Calibration.Splitting
open MeasureTheory Directions Independent Empirical Set Targets
open scoped RealInnerProductSpace
variable {n m : ℕ}

def column (s : ℝ) : Vec 2 := (WithLp.equiv 2 _).symm ![(1:ℝ),1+s]
def sensor (s : ℝ) : Fin 3 → Vec 2 := ![column 0,column s,column (-s)]
def reading (s : ℝ) (x : Fin 3 → ℝ) (e : Vec 2) := e + ∑ i, x i • sensor s i

theorem differential (s : ℝ) (x : Fin 3 → ℝ) (e : Vec 2) :
    reading s x e 1 - reading s x e 0 = s*(x 1-x 2) + e 1 - e 0 := by
  simp only [reading,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  change e 1 + (x 0 * (1+0) + (x 1 * (1+s) + x 2 * (1+ -s))) -
    (e 0 + (x 0 * 1 + (x 1 * 1 + x 2 * 1))) = _
  ring

theorem shift (s : ℝ) : dist (column s) (column 0) = |s| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_eq_sum,Fin.sum_univ_two,sq_abs]
  change (1-1)*(1-1) + ((1+s)-(1+0))*((1+s)-(1+0)) = _
  ring

theorem separation (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    s ≤ factorGap (by decide) (sensor s) ∧ factorGap (by decide) (sensor s) ≤ 4*s := by
  have lower (a b : ℝ) : |a-b| ≤ dist (factor (column a)) (factor (column b)) := by
    rw [dist_eq_norm]
    apply le_trans _ (PiLp.norm_apply_le _ (0,1))
    change |a-b| ≤ ‖(1:ℝ)*(1+a)-1*(1+b)‖
    rw [Real.norm_eq_abs,show (1:ℝ)*(1+a)-1*(1+b)=a-b by ring]
  constructor
  · rw [le_gap]
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | skip
    all_goals
      simp only [sensor,Fin.isValue,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
        Matrix.cons_val_succ]
      apply le_trans _ (lower _ _)
      rw [le_abs]
      rcases hs with ⟨hs,_⟩
      first | left; linarith | right; linarith
  · apply le_trans (Finset.inf'_le _ (show ((1,0) : Fin 3 × Fin 3) ∈
      (Finset.univ : Finset (Fin 3)).offDiag by decide))
    change dist (factor (column s)) (factor (column 0)) ≤ _
    apply le_trans (factor_le _ _)
    rw [← dist_eq_norm,shift,abs_of_nonneg hs.1,mul_comm]
    apply mul_le_mul_of_nonneg_right _ hs.1
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← real_inner_self_eq_norm_sq,inner_eq_sum,Fin.sum_univ_two]
    change (1+1)*(1+1)+((1+s)+(1+0))*((1+s)+(1+0)) ≤ (4:ℝ)^2
    nlinarith [hs.1,hs.2]

theorem even_quadratic {f : ℝ → ℝ} (hc : ContDiff ℝ 2 f) (he : ∀ s, f (-s) = f s) :
    HasDerivAt f 0 0 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1, |f s - f 0| ≤ C*s^2 := by
  have hd := (hc.differentiable (by norm_num) 0).hasDerivAt
  have hd' : HasDerivAt f (deriv f 0 * -1) 0 := by
    have h : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by simpa using hd
    have hw : f ∘ Neg.neg = f := funext he
    have e := h.comp 0 (hasDerivAt_neg (0:ℝ))
    rwa [hw] at e
  have hz : HasDerivAt f 0 0 := by
    have h := hd.unique hd'
    have e : deriv f 0 = 0 := by linarith
    rwa [e] at hd
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n:=1) (zero_le_one' ℝ) hc.contDiffOn
  refine ⟨hz,|C|,abs_nonneg _,fun s hs => ?_⟩
  have hw : derivWithin f (Icc 0 1) 0 = 0 := hz.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.mpr zero_le_one))
  have ht := hC s hs
  rw [taylorWithinEval_succ,iteratedDerivWithin_one,hw,smul_zero,add_zero] at ht
  simp [taylor_within_apply] at ht
  exact le_trans ht (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))

def response (p noise : ℝ) (D : ℝ → Fin m → Vec n) (v : Vec n) (s : ℝ) :=
  Real.exp (-(1^2/2) * noise) * amplitude p (D s) v

theorem permutation (p noise : ℝ) (D : ℝ → Fin m → Vec n) (v : Vec n)
    (π : Equiv.Perm (Fin m)) (hs : ∀ s i, D (-s) i = D s (π i)) (s : ℝ) :
    response p noise D v (-s) = response p noise D v s := by
  unfold response amplitude
  simp only [Direct.squares,hs]
  exact congrArg (_ * ·) (Equiv.prod_comp π
    (fun i => p * Real.exp (-(1^2/2)*⟪v,D s i⟫^2) + (1-p)))

theorem quadratic (p noise : ℝ) (D : ℝ → Fin m → Vec n) (v : Vec n)
    (π : Equiv.Perm (Fin m)) (hs : ∀ s i, D (-s) i = D s (π i))
    (hc : ∀ i, ContDiff ℝ 2 (fun s => ⟪v,D s i⟫)) :
    HasDerivAt (response p noise D v) 0 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1,
        |response p noise D v s - response p noise D v 0| ≤ C*s^2 := by
  apply even_quadratic _ (permutation _ _ _ _ π hs)
  unfold response amplitude
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (contDiff_const.mul (contDiff_const.mul ((hc i).pow 2)).exp).add contDiff_const

theorem swap (s : ℝ) (i : Fin 3) :
    sensor (-s) i = sensor s (Equiv.swap 1 2 i) := by
  fin_cases i <;> simp [sensor,Equiv.swap_apply_of_ne_of_ne (show (0:Fin 3) ≠ 1 by decide) (show (0:Fin 3) ≠ 2 by decide)]

theorem vibration (p noise : ℝ) (v : Vec 2) :
    HasDerivAt (response p noise sensor v) 0 0 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1,
      |response p noise sensor v s - response p noise sensor v 0| ≤ C*s^2 := by
  apply quadratic _ _ _ _ _ swap
  have h (t : ℝ) : ⟪v,column t⟫ = v 0 * 1 + v 1 * (1+t) := by
    rw [inner_eq_sum,Fin.sum_univ_two];rfl
  intro i
  fin_cases i <;> simp [sensor,h]
  · exact contDiff_const
  · exact contDiff_const.add (contDiff_const.mul (contDiff_const.add contDiff_id))
  · exact contDiff_const.add (contDiff_const.mul (contDiff_const.add contDiff_id.neg))

theorem reverse_grid (hm : 2 ≤ m) (i : Fin m) :
    Examples.grid m (Fin.revPerm i) = -Examples.grid m i := by
  have he : (i.rev.val : ℝ) + i.val + 1 = m := by
    exact_mod_cast (show i.rev.val + i.val + 1 = m by rw [Fin.val_rev];omega)
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h' : (m:ℝ) - 1 ≠ 0 := by linarith
  change -1 + 2*(i.rev.val:ℝ)/((m:ℝ)-1) = -(-1+2*(i.val:ℝ)/((m:ℝ)-1))
  rw [Fin.val_rev] at he
  field_simp
  linarith

theorem first_power (hm : 2 ≤ m) (s : ℝ) :
    (∑ i, s * Examples.grid m i) = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm (n:=m)) (fun i => s * Examples.grid m i)
  simp only [reverse_grid hm,mul_neg,Finset.sum_neg_distrib] at h
  linarith

def splitPath (m : ℕ) (s : ℝ) := Angles.path (n:=2) (by decide) 1 s (Examples.grid m)

theorem exact_split (hm : 2 ≤ m) (p noise : ℝ) (v : Vec 2) :
    HasDerivAt (response p noise (splitPath m) v) 0 0 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1,
      |response p noise (splitPath m) v s - response p noise (splitPath m) v 0| ≤ C*s^2 := by
  apply quadratic _ _ _ _ Fin.revPerm
  · intro s i
    simp only [splitPath,Angles.path,reverse_grid hm,neg_mul,mul_neg]
  intro i
  simp only [splitPath,Angles.path,Angles.direction,real_inner_smul_right,inner_add_right]
  exact contDiff_const.mul (((contDiff_id.mul contDiff_const).cos.mul contDiff_const).add
    ((contDiff_id.mul contDiff_const).sin.mul contDiff_const))

theorem near_split (s : ℝ) (h : Fin m → ℝ) :
    (∑ i, ((0.035+s)*h i)^2) - (∑ i, (0.035*h i)^2) =
      (s^2+0.07*s) * ∑ i, (h i)^2 := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] (M : Model Θ Ω m n)

/-- The scalar response used above is exactly the population feature. -/
theorem population (θ : Θ) (v : Vec n) {D : ℝ → Fin m → Vec n} {s : ℝ}
    (h : M.D θ = D s) :
    mean (M.law θ) v = response (M.p θ) ⟪v,M.cov θ v⟫ D v s := by
  rw [formula,h];rfl

theorem characteristic (θ : Θ) (v : Vec n) :
    charFun (M.law θ) v = (mean (M.law θ) v : ℂ) := by
  have e : charFun (M.law θ) v =
      charFun ((M.law θ).map (fun x => ⟪v,x⟫)) 1 := by
    have hm : Measurable (fun x => ⟪v,x⟫) := (continuous_const.inner continuous_id).measurable
    rw [charFun_apply,charFun_apply_real,integral_map hm.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [Complex.ofReal_one,one_mul,real_inner_comm v]
  rw [e,M.projection,mixture_char (M.activation θ).1.le (M.activation θ).2.le,
    Features.laplace_factorization,formula]
  rfl

theorem law_swap (M : Model Θ Ω 3 2) (θ u : Θ) {s : ℝ}
    (hD : M.D θ = sensor (-s)) (hE : M.D u = sensor s)
    (hp : M.p θ = M.p u) (hc : M.cov θ = M.cov u) :
    M.law θ = M.law u := by
  letI prob (a : Θ) : IsProbabilityMeasure (M.law a) := by
    letI := M.probability a
    exact isProbabilityMeasure_map (signal_measurable (M.source a) (M.D a)).aemeasurable
  apply Measure.ext_of_charFun
  funext v
  rw [characteristic,characteristic,population M θ v hD,population M u v hE,hp,hc,
    permutation _ _ _ _ _ swap s]

end Calibration.Splitting
