import Calibration.Cancellation

/-!
# Uniform frequency bounds for angular characteristic functions

We split off the noise Gaussian. Each remaining signal factor and all its
scale derivatives have polynomial growth in the Fourier variable, uniformly
over the entire real scale axis. This supplies the two frequency-side
regularity hypotheses of the Fourier transfer theorem.
-/

noncomputable section
namespace Calibration.Frequency
open MeasureTheory Cancellation

variable {E : Type*} [NormedAddCommGroup E]
  {F G : E → ℝ → ℝ} {n : ℕ}

/-- A polynomial majorant independent of scale, and continuity in frequency. -/
def Growth (F : E → ℝ → ℝ) : Prop :=
  (∀ s, Continuous fun t => F t s) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ t s, |F t s| ≤ A * (max 1 (‖t‖ ^ 2)) ^ d

theorem Growth.bounded {A : ℝ} (ha : 0 ≤ A) (hc : ∀ s, Continuous fun t => F t s)
    (hb : ∀ t s, |F t s| ≤ A) : Growth F := by
  exact ⟨hc,A,ha,0,fun t s => by simpa using hb t s⟩

theorem Growth.add (hf : Growth F) (hg : Growth G) :
    Growth (fun t s => F t s + G t s) := by
  obtain ⟨cf,A,ha,d,hf⟩ := hf
  obtain ⟨cg,B,hb,e,hg⟩ := hg
  refine ⟨fun s => (cf s).add (cg s), A+B, add_nonneg ha hb, max d e, fun t s => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((hf t s).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_max_left _ _) (le_max_left _ _)) ha))
    ((hg t s).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_max_left _ _) (le_max_right _ _)) hb)))

theorem Growth.mul (hf : Growth F) (hg : Growth G) :
    Growth (fun t s => F t s * G t s) := by
  obtain ⟨cf,A,ha,d,hf⟩ := hf
  obtain ⟨cg,B,hb,e,hg⟩ := hg
  refine ⟨fun s => (cf s).mul (cg s), A*B, mul_nonneg ha hb, d+e, fun t s => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm A B]
  exact mul_le_mul (hf t s) (hg t s) (abs_nonneg _) ((abs_nonneg _).trans (hf t s))

/-- Finite differentiability with a polynomial bound at each order. -/
def Jet : ℕ → (E → ℝ → ℝ) → Prop
  | 0, F => Growth F
  | n+1, F => Growth F ∧ ∃ G : E → ℝ → ℝ,
      (∀ t s, HasDerivAt (F t) (G t s) s) ∧ Jet n G

theorem Jet.base (hf : Jet n F) : Growth F := by
  cases n with
  | zero => exact hf
  | succ n => exact hf.1

theorem Jet.down (hf : Jet (n+1) F) : Jet n F := by
  induction n generalizing F with
  | zero => exact hf.1
  | succ n ih =>
    obtain ⟨h,G,hg,hG⟩ := hf
    exact ⟨h,G,hg,ih hG⟩

theorem Jet.add (hf : Jet n F) (hg : Jet n G) :
    Jet n (fun t s => F t s + G t s) := by
  induction n generalizing F G with
  | zero => exact hf.base.add hg.base
  | succ n ih =>
    obtain ⟨f,U,hu,hU⟩ := hf
    obtain ⟨g,V,hv,hV⟩ := hg
    exact ⟨f.add g,_,fun t s => (hu t s).add (hv t s), ih hU hV⟩

theorem Jet.mul (hf : Jet n F) (hg : Jet n G) :
    Jet n (fun t s => F t s * G t s) := by
  induction n generalizing F G with
  | zero => exact hf.base.mul hg.base
  | succ n ih =>
    have ff := hf.down
    have gg := hg.down
    obtain ⟨f,U,hu,hU⟩ := hf
    obtain ⟨g,V,hv,hV⟩ := hg
    refine ⟨f.mul g, fun t s => U t s * G t s + F t s * V t s, ?_,
      (ih hU gg).add (ih ff hV)⟩
    exact fun t s => (hu t s).mul (hv t s)

theorem Jet.exp (hf : Jet n F) (hn : ∀ t s, F t s ≤ 0) :
    Jet n (fun t s => Real.exp (F t s)) := by
  have h : Growth (fun t s => Real.exp (F t s)) := by
    refine Growth.bounded zero_le_one (fun s => (hf.base.1 s).rexp) (fun t s => ?_)
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (hn t s)
  induction n generalizing F with
  | zero => exact h
  | succ n ih =>
    have ff := hf.down
    obtain ⟨_,U,hu,hU⟩ := hf
    refine ⟨h,fun t s => Real.exp (F t s) * U t s,fun t s => (hu t s).exp, ?_⟩
    exact (ih ff hn h).mul hU

theorem Jet.fixed {f : E → ℝ} (hf : Growth (fun t _ => f t)) :
    Jet n (fun t _ => f t) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    refine ⟨hf,fun _ _ => 0,fun t s => hasDerivAt_const s (f t), ih (f := fun _ => 0) ?_⟩
    exact Growth.bounded (le_refl 0) (fun _ => continuous_const) (by simp)

theorem Jet.const (a : ℝ) : Jet n (fun _ : E => fun _ => a) :=
  fixed (Growth.bounded (abs_nonneg a) (fun _ => continuous_const) (fun _ _ => le_rfl))

theorem Jet.linear {f : E → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : Continuous f)
    (h : ∀ t, |f t| ≤ A * ‖t‖) : Jet n (fun t _ => f t) := by
  refine fixed ⟨fun _ => hf,A,hA,1,fun t _ => ?_⟩
  rw [pow_one]
  refine (h t).trans (mul_le_mul_of_nonneg_left ?_ hA)
  rcases le_total ‖t‖ 1 with he|he
  · exact le_max_of_le_left he
  · exact le_max_of_le_right (by nlinarith)

theorem Jet.sincos (w : ℝ) :
    Jet n (fun _ : E => fun s => Real.sin (w*s)) ∧
    Jet n (fun _ : E => fun s => Real.cos (w*s)) := by
  have hs : Growth (fun _ : E => fun s => Real.sin (w*s)) :=
    Growth.bounded zero_le_one (fun _ => continuous_const) (fun _ _ => Real.abs_sin_le_one _)
  have hc : Growth (fun _ : E => fun s => Real.cos (w*s)) :=
    Growth.bounded zero_le_one (fun _ => continuous_const) (fun _ _ => Real.abs_cos_le_one _)
  induction n with
  | zero => exact ⟨hs,hc⟩
  | succ n ih =>
    constructor
    · refine ⟨hs,fun _ s => Real.cos (w*s) * w, fun _ s => ?_, ih.2.mul (const w)⟩
      simpa using ((hasDerivAt_id' s).const_mul w).sin
    · refine ⟨hc,fun _ s => Real.sin (w*s) * (-w), fun _ s => ?_, ih.1.mul (const (-w))⟩
      simpa [neg_mul] using ((hasDerivAt_id' s).const_mul w).cos

theorem Jet.scale (hf : Jet n F) (c : E → ℝ) :
    ∃ G : E → ℝ → ℝ, Growth G ∧
      ∀ t s, iteratedDeriv n (fun w => c t * F t w) s = c t * G t s := by
  induction n generalizing F with
  | zero => exact ⟨F,hf,fun _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨_,U,hu,hU⟩ := hf
    obtain ⟨Y,hy,hY⟩ := ih hU
    refine ⟨Y,hy,fun t s => ?_⟩
    rw [iteratedDeriv_succ', show deriv (fun w => c t * F t w) =
      (fun w => c t * U t w) by funext w; exact ((hu t w).const_mul _).deriv]
    exact hY _ _

variable {m : ℕ} {p g A : ℝ} {a b c : E → ℝ}

/-- The signal factor of the characteristic function, before adding noise. -/
def signal (x : Fin m → ℝ) (p g : ℝ) (a b : E → ℝ) (t : E) (s : ℝ) : ℝ :=
  ∏ i, (1-p+p * Real.exp ((-(g^2) / 2) *
    (a t * Real.cos (x i * s) + b t * Real.sin (x i * s))^2))

theorem signal_jet (x : Fin m → ℝ) (hA : 0 ≤ A) (ha : Continuous a) (hb : Continuous b)
    (ha' : ∀ t, |a t| ≤ A * ‖t‖) (hb' : ∀ t, |b t| ≤ A * ‖t‖) :
    Jet n (signal x p g a b) := by
  unfold signal
  generalize (Finset.univ : Finset (Fin m)) = I
  induction I using Finset.induction_on with
  | empty => simpa using (Jet.const (E := E) (n := n) 1)
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    have hsc := Jet.sincos (E := E) (n := n) (x i)
    have hf := ((Jet.linear hA ha ha').mul hsc.2).add ((Jet.linear hA hb hb').mul hsc.1)
    apply Jet.mul _ ih
    apply Jet.add (Jet.const (1-p))
    apply Jet.mul (Jet.const p)
    apply Jet.exp
    · simp only [sq]
      exact (Jet.const (-(g*g)/2)).mul (hf.mul hf)
    · exact fun _ _ => mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)) (sq_nonneg _)

omit [NormedAddCommGroup E] in
/-- The additive log representation equals a finite product times the noise Gaussian. -/
theorem angular_factor (x : Fin m → ℝ) (hp : 0 < p) (hp' : p < 1) (t : E) :
    angularCF x p g a b c t = fun s => Real.exp (c t) * signal x p g a b t s := by
  funext s
  unfold angularCF
  rw [Function.comp_apply, logPath, Real.exp_add, Real.exp_sum, signal]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold angularLog
  exact Real.exp_log (add_pos (sub_pos.mpr hp') (mul_pos hp (Real.exp_pos _)))

/-- Gaussian decay with one half of its exponent reserved for absorbing
the signal derivatives' polynomial growth. -/
theorem gaussian_domination {d : ℕ} {δ : ℝ} (hd : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r c : ℝ, c ≤ -δ * r^2 →
      Real.exp c * (max 1 (r^2))^d ≤ D * Real.exp (-(δ/2) * r^2) := by
  let L := (d.factorial : ℝ) / (δ/2)^d
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨1 + L,by positivity,fun r c hc => ?_⟩
  have hr : 0 ≤ δ/2 * r^2 := by positivity
  have hm : (max 1 (r^2))^d ≤ (1+L) * Real.exp (δ/2 * r^2) := by
    rcases le_total (r^2) 1 with he|he
    · rw [max_eq_left he, one_pow]
      exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hl) (Real.one_le_exp hr)
    · rw [max_eq_right he]
      have hh := Real.pow_div_factorial_le_exp _ hr d
      rw [div_le_iff₀ (show 0 < (d.factorial : ℝ) by positivity), mul_pow] at hh
      refine le_trans (b := L * Real.exp (δ/2 * r^2)) ?_
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)
      unfold L
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, mul_comm (d.factorial : ℝ)]
      exact hh
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Full frequency-side derivative bound, valid at every scale and derivative
order for arbitrary roots. A bounded continuous kernel includes the ordinary
cosine inversion kernel. -/
theorem angular_envelope (x : Fin m → ℝ) (g : ℝ) {W : E → ℝ} {δ L : ℝ}
    (hp : 0 < p) (hp' : p < 1)
    (hA : 0 ≤ A) (ha : Continuous a) (hb : Continuous b)
    (ha' : ∀ t, |a t| ≤ A * ‖t‖) (hb' : ∀ t, |b t| ≤ A * ‖t‖)
    (hc : Continuous c) (hd : 0 < δ) (hc' : ∀ t, c t ≤ -δ * ‖t‖^2)
    (hW : Continuous W) (hL : 0 ≤ L) (hW' : ∀ t, |W t| ≤ L) (j : ℕ) :
    (∀ s, AEStronglyMeasurable
      (fun t => W t * iteratedDeriv j (angularCF x p g a b c t) s) volume) ∧
    ∃ bound : E → ℝ, Integrable bound ∧
      ∀ t s, ‖W t * iteratedDeriv j (angularCF x p g a b c t) s‖ ≤ bound t := by
  obtain ⟨G,⟨cG,K,hK,d,hG⟩,he⟩ :=
    (signal_jet (n := j) (p := p) (g := g) x hA ha hb ha' hb').scale (fun t => Real.exp (c t))
  have hder (t : E) (s : ℝ) :
      iteratedDeriv j (angularCF x p g a b c t) s = Real.exp (c t) * G t s := by
    rw [angular_factor x hp hp']
    exact he t s
  constructor
  · intro s
    simp only [hder]
    exact (hW.mul (hc.rexp.mul (cG s))).aestronglyMeasurable
  obtain ⟨D,hD,hdD⟩ := gaussian_domination (d := d) hd
  have hg : Integrable (fun t : E => Real.exp (-(δ/2) * ‖t‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (↑(δ/2 : ℝ) : ℂ)) (by simpa using half_pos hd) 0 (0 : E)).norm
    simpa only [zero_mul, add_zero, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal] using h
  refine ⟨_,hg.const_mul (L*K*D),fun t s => ?_⟩
  rw [Real.norm_eq_abs,hder,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul (hW' t) (mul_le_mul_of_nonneg_left (hG t s) (Real.exp_pos _).le)
    (by positivity) hL).trans ?_
  rw [mul_left_comm (Real.exp (c t)) K, ← mul_assoc, mul_assoc (L*K)]
  exact mul_le_mul_of_nonneg_left (hdD ‖t‖ (c t) (hc' t)) (mul_nonneg hL hK)


/-- The two frequency premises in the exact quantifier order required by
`Cancellation.angular_fourier_transfer`. No regularity of the roots in the
second parameter is needed at this stage. -/
theorem angular_inputs {U J : Set ℝ} (x : ℝ → Fin (n+1) → ℝ) (g : ℝ)
    {W : E → E → ℝ} {δ L : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hA : 0 ≤ A) (ha : Continuous a) (hb : Continuous b)
    (ha' : ∀ t, |a t| ≤ A * ‖t‖) (hb' : ∀ t, |b t| ≤ A * ‖t‖)
    (hc : Continuous c) (hd : 0 < δ) (hc' : ∀ t, c t ≤ -δ * ‖t‖^2)
    (hW : ∀ z, Continuous (W z)) (hL : 0 ≤ L) (hW' : ∀ z t, |W z t| ≤ L) :
    (∀ z u, u ∈ U → ∀ j ≤ n, ∀ s ∈ J, AEStronglyMeasurable
      (fun t => W z t * iteratedDeriv j (angularCF (x u) p g a b c t) s) volume) ∧
    (∀ z u, u ∈ U → ∀ j ≤ n, ∃ bound : E → ℝ, Integrable bound ∧
      ∀ t s, s ∈ J →
        ‖W z t * iteratedDeriv j (angularCF (x u) p g a b c t) s‖ ≤ bound t) := by
  have h (z : E) (u : ℝ) (j : ℕ) :=
    angular_envelope (x u) g hp hp' hA ha hb ha' hb' hc hd hc' (hW z) hL (hW' z) j
  refine ⟨fun z u _ j _ s _ => (h z u j).1 s, fun z u _ j _ => ?_⟩
  obtain ⟨B,hB,hB'⟩ := (h z u j).2
  exact ⟨B,hB,fun t s _ => hB' t s⟩

open scoped RealInnerProductSpace

/-- Angular transfer for linear coordinate functions, a coercive noise
covariance and a cosine inversion kernel. Only the inversion identity for
the density is required. The normalization is an arbitrary fixed scalar. -/
theorem cosine_transfer {U : Set ℝ} {S δ : ℝ}
    (x : ℝ → Fin (n+1) → ℝ) (g κ : ℝ) (v w : E) (Q : E →L[ℝ] E)
    (hp : 0 < p) (hp' : p < 1) (hS : 0 < S) (hd : 0 < δ)
    (hQ : ∀ t, δ * ‖t‖^2 ≤ ⟪t, Q t⟫)
    (f : ℝ → ℝ → E → ℝ)
    (hinv : ∀ z u, u ∈ U → ∀ s ∈ Set.Icc 0 S,
      f s u z = ∫ t, κ * Real.cos ⟪z, t⟫ *
        angularCF (x u) p g (fun y => ⟪v,y⟫) (fun y => ⟪w,y⟫)
          (fun y => -⟪y,Q y⟫ / 2) t s) :
    ∀ z u, u ∈ U → ∀ k : ℕ, k < n+1 →
      iteratedDerivWithin k (fun s => f s u z) (Set.Icc 0 S) 0 =
        ∫ t, κ * Real.cos ⟪z, t⟫ *
          frequencyDerivative (x u) p g (fun y => ⟪v,y⟫) (fun y => ⟪w,y⟫)
            (fun y => -⟪y,Q y⟫ / 2) k t := by
  have h := angular_inputs (U := U) (J := Set.univ)
    (a := fun y => ⟪v,y⟫) (b := fun y => ⟪w,y⟫) (c := fun y => -⟪y,Q y⟫ / 2)
    (W := fun z t => κ * Real.cos ⟪z, t⟫)
    x g hp hp' (show 0 ≤ ‖v‖ + ‖w‖ by positivity)
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    (fun t => (abs_real_inner_le_norm v t).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg w)) (norm_nonneg _)))
    (fun t => (abs_real_inner_le_norm w t).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (norm_nonneg v)) (norm_nonneg _)))
    (by fun_prop) (half_pos hd) (fun t => by linarith [hQ t])
    (by intro z; fun_prop) (abs_nonneg κ)
    (fun z t => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  exact angular_fourier_transfer hS hp hp' isOpen_univ (Set.subset_univ _)
    _ _ _ x _ f hinv h.1 h.2

end Calibration.Frequency
