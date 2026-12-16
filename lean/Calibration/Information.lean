import Calibration.Likelihood
import Calibration.Minimax

/-!
# Information at a fixed resolution and factor separation

The lower bound uses only separation of the first dictionary. The upper bound uses
the geometry of the two-parameter path and its two whitened Pearson estimates.
The TV bounds apply directly to observations in the original coordinates.
-/

noncomputable section
open MeasureTheory Set
open Calibration.Testing Calibration.Product Calibration.Upper
open Calibration.Cancellation Calibration.Likelihood

namespace Calibration.Information

variable {Ω V T Θ J : Type*} [MeasurableSpace Ω] [MeasureSpace V]
    [MetricSpace T] [Fintype J]
variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Directed divergence in the common whitened coordinates. -/
def chi (f g : V → ℝ) := ∫ z, (f z - g z)^2 / g z

/-- Recovery resolution and separation enter with different powers. -/
def scale (m : ℕ) (ρ Δ : ℝ) : ℝ := ρ^2 * Δ^(2*(m-1))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem tv_symm (P Q : Measure Ω) : tv P Q = tv Q P := by
  unfold tv
  simp_rw [abs_sub_comm (P.real _) (Q.real _)]

theorem tv_square {f g : V → ℝ} (e : Ω ≃ᵐ V)
    (hf : Density (P.map e) f) (hg : Density (Q.map e) g)
    (hi : Integrable (fun z => (f z - g z)^2 / g z)) :
    (2 * tv P Q)^2 ≤ chi f g := by
  obtain ⟨_, hL, hL₂, hevent, heq⟩ := raw_ratio e hf hg hi
  let L := fun w => f (e w) / g (e w)
  have hc : ∀ A : Set Ω, MeasurableSet A → P.real A - Q.real A = ∫ w in A, L w - 1 ∂Q := by
    intro A hA
    rw [hevent A hA, integral_sub hL.integrableOn (integrable_const _), setIntegral_const,
      smul_eq_mul, mul_one]
  have hm := hevent univ MeasurableSet.univ
  rw [measureReal_univ_eq_one, setIntegral_univ] at hm
  have h := twice_tv_le_sqrt_pearson (fun w => L w - 1)
    (hL.sub (integrable_const _)) (centered_second L hL hL₂ hm.symm).1 hc
  unfold chi
  rw [← heq]
  exact (Real.le_sqrt (mul_nonneg (by norm_num) (tv_nonneg P Q))
    (integral_nonneg (fun _ => sq_nonneg _))).mp h

theorem sample_tv_square (N : ℕ) {f g : V → ℝ} (e : Ω ≃ᵐ V)
    (hf : Density (P.map e) f) (hg : Density (Q.map e) g)
    (hi : Integrable (fun z => (f z - g z)^2 / g z)) :
    tv (Measure.pi (fun _ : Fin N => P)) (Measure.pi (fun _ : Fin N => Q))^2 ≤
      N * chi f g / 2 := by
  obtain ⟨hpos, hL, hL₂, hevent, heq⟩ := raw_ratio e hf hg hi
  unfold chi
  rw [← heq]
  exact product_tv_sq N _ hpos hL hL₂ hevent

theorem feature_distance (law : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (law θ)]
    (φ : J → Ω → ℝ) (hφ : ∀ j, Measurable (φ j)) (hb : ∀ j w, |φ j w| ≤ 1)
    (x y : Θ) :
    dist (population law φ x) (population law φ y) ≤ 2 * tv (law x) (law y) := by
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) (tv_nonneg _ _))).mpr
  intro j
  rw [Real.dist_eq]
  exact feature_le_twice_tv _ _ _ (hφ j) (hb j)

/-- Lower direction of 'eq:sep-information', independent of the angular path. -/
theorem inverse_lower {b : Θ → J → ℝ} {target : Θ → T} {gap : Θ → ℝ} {m : ℕ} {C : ℝ}
    (hi : Inverse b target gap m C) (hC : 0 < C) (x y : Θ) (hx : 0 < gap x) :
    scale m (dist (target x) (target y)) (gap x) / C^2 ≤ dist (b x) (b y)^2 := by
  have hg : 0 < gap x ^ (m-1) := pow_pos hx _
  have ht := hi.linear x hx y
  rw [div_mul_eq_mul_div, le_div_iff₀ hg] at ht
  have hsq := pow_le_pow_left₀ (mul_nonneg dist_nonneg hg.le) ht 2
  rw [scale, Nat.mul_comm 2 (m-1), pow_mul, ← mul_pow, div_le_iff₀ (by positivity)]
  rw [mul_pow C, mul_comm (C^2)] at hsq
  exact hsq

theorem geometry_lower {m : ℕ} {ρ Δ a c s η : ℝ} (hm : 0 < m)
    (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    (hρ : c*s*|η| ≤ ρ) (hΔ : a*s ≤ Δ) :
    (c * a^(m-1))^2 * (η^2 * s^(2*m)) ≤ scale m ρ Δ := by
  have h₁ := pow_le_pow_left₀ (show 0 ≤ c*s*|η| by positivity) hρ 2
  have h₂ := pow_le_pow_left₀ (mul_pos ha hs).le hΔ (2*(m-1))
  apply le_trans _ (mul_le_mul h₁ h₂ (by positivity) (sq_nonneg ρ))
  rw [mul_pow, mul_pow (c*s), sq_abs, mul_pow a s, Nat.mul_comm 2 (m-1),
    Nat.mul_comm 2 m, pow_mul, pow_mul, pow_mul, mul_pow]
  rw [show s^m = s^(m-1) * s by rw [← pow_succ, Nat.sub_add_cancel hm]]
  exact le_of_eq (by ring)


/-- Equation 'eq:sep-information' with explicit two-sided constants. For the observation
pair, both directed divergences are squeezed between the same two multiples of
ρ² Δ^(2(m−1)). The upper bound also controls TV for every IID sample size. -/
theorem separation_information (law : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (law θ)]
    (u : J → Ω → ℝ) (hu : ∀ j, Measurable (u j))
    {target : Θ → T} {gap : Θ → ℝ} {m : ℕ} {C K a c s η : ℝ}
    (hi : Inverse (population law (cosine u)) target gap m C)
    (hm : 0 < m) (hC : 0 < C) (hK : 0 ≤ K)
    (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    (x y : Θ) (hρ : c*s*|η| ≤ dist (target x) (target y)) (hΔ : a*s ≤ gap x)
    (e : Ω ≃ᵐ V) {f g : V → ℝ}
    (hf : Density ((law x).map e) f) (hg : Density ((law y).map e) g)
    (hχ : PearsonAtMost f g (K * η^2 * s^(2*m)))
    (hχ' : PearsonAtMost g f (K * η^2 * s^(2*m))) :
    let I := scale m (dist (target x) (target y)) (gap x)
    let R := K / (c * a^(m-1))^2
    let δ := dist (population law (cosine u) x) (population law (cosine u) y)
    I / C^2 ≤ δ^2 ∧ δ^2 ≤ (2 * tv (law x) (law y))^2 ∧
    (2 * tv (law x) (law y))^2 ≤ min (chi f g) (chi g f) ∧
    max (chi f g) (chi g f) ≤ R * I ∧
    (∀ N : ℕ, tv (Measure.pi (fun _ : Fin N => law x))
      (Measure.pi (fun _ : Fin N => law y))^2 ≤ N * (R * I) / 2) := by
  intro I R δ
  have hgeom := geometry_lower hm ha hc hs hρ hΔ
  have hupper : K * η^2 * s^(2*m) ≤ R * I := by
    unfold R
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ = K * ((c * a^(m-1))^2 * (η^2 * s^(2*m))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom hK
  have hfor : chi f g ≤ R * I := hχ.2.trans hupper
  have hrev : chi g f ≤ R * I := hχ'.2.trans hupper
  refine ⟨inverse_lower hi hC x y ((mul_pos ha hs).trans_le hΔ), ?_, ?_,
    max_le hfor hrev, ?_⟩
  · exact pow_le_pow_left₀ dist_nonneg (feature_distance law (cosine u)
      (fun j => Real.continuous_cos.measurable.comp (hu j))
      (fun _ _ => Real.abs_cos_le_one _) x y) 2
  · apply le_min (tv_square e hf hg hχ.1)
    rw [tv_symm]
    exact tv_square e hg hf hχ'.1
  · intro N
    exact (sample_tv_square N e hf hg hχ.1).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfor (by positivity)) (by norm_num))



/-- Construct the single-observation alternatives used by Minimax.sharp_rates.
The hypotheses concern geometry, the law of the whitened observation, ordinary
inversion, and domination of derivatives. In particular no differentiated inversion,
commutation of mixed derivatives, likelihood or divergence estimate is assumed. -/
theorem alternatives_from_inversion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (law : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (law θ)]
    (target : Θ → T) (gap : Θ → ℝ) (e : Ω ≃ᵐ E)
    {n d : ℕ} {a c S H p g A B : ℝ} {U : Set ℝ}
    (hS : 0 < S) (hp : 0 < p) (hp' : p < 1) (hA : 0 ≤ A) (hB : 0 < B)
    (hopen : IsOpen U) (hsub : Icc 0 S ⊆ U)
    (u v r : E → ℝ) (x : ℝ → Fin (n+1) → ℝ)
    (hroot : ∀ η ∈ Ioc 0 H, rootPoly (x η) = rootPoly (x 0) + Polynomial.C η)
    (W : E → E → ℝ) (f : ℝ → ℝ → E → ℝ)
    (hinv : ∀ z b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S,
      f s b z = ∫ t, W z t * angularCF (x b) p g u v r t s)
    (hmeas : ∀ z b, b ∈ Icc 0 H → ∀ j ≤ n, ∀ s ∈ U, AEStronglyMeasurable
      (fun t => W z t * iteratedDeriv j (angularCF (x b) p g u v r t) s) volume)
    (henv : ∀ z b, b ∈ Icc 0 H → ∀ j ≤ n, ∃ bound : E → ℝ, Integrable bound ∧
      ∀ t s, s ∈ U →
        ‖W z t * iteratedDeriv j (angularCF (x b) p g u v r t) s‖ ≤ bound t)
    (hdens : ∀ s ∈ Ioc 0 S, ∀ b ∈ Icc 0 H, Measurable (f s b))
    (hsmooth : ∀ z b, b ∈ Icc 0 H →
      ContDiffOn ℝ (n + 1) (fun q => f q b z) (Icc 0 S))
    (hdiff : ∀ z s, s ∈ Icc 0 S → ∀ b ∈ Icc 0 H, DifferentiableAt ℝ
      (fun w => iteratedDerivWithin (n+1) (fun q => f q w z) (Icc 0 S) s) b)
    (hbound : ∀ z s, s ∈ Icc 0 S → ∀ b ∈ Icc 0 H,
      ‖deriv (fun w => iteratedDerivWithin (n+1) (fun q => f q w z) (Icc 0 S) s) b‖ ≤
        A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5))
    (hfloor : ∀ s ∈ Ioc 0 S, ∀ b ∈ Icc 0 H, ∀ z,
      B * Real.exp (-2 * ‖z‖ ^ 2 / 3) ≤ f s b z)
    (hpath : ∀ s ∈ Ioc 0 S, ∀ η ∈ Ioc 0 H, ∃ i j,
      a*s ≤ gap i ∧ a*s ≤ gap j ∧ c*s*η ≤ dist (target i) (target j) ∧
      (law i).map e = volume.withDensity (fun z => ENNReal.ofReal (f s 0 z)) ∧
      (law j).map e = volume.withDensity (fun z => ENNReal.ofReal (f s η z))) :
    ∃ K : ℝ, 0 < K ∧ Minimax.Alternatives law target gap (n+1) a c K S H := by
  let K := max 1 (pearsonConstant E A B d)
  refine ⟨K, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro s η hs hs' he he'
  have hsI : s ∈ Ioc 0 S := ⟨hs, hs'⟩
  have heI : η ∈ Ioc 0 H := ⟨he, he'⟩
  have h0 : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, he.le.trans he'⟩
  have h1 : η ∈ Icc 0 H := ⟨he.le, he'⟩
  have hpair : ({0, η} : Set ℝ) ⊆ Icc 0 H := pair_subset_iff.mpr ⟨h0, h1⟩
  have hseg : uIcc 0 η ⊆ Icc 0 H := by
    rw [uIcc_of_le he.le]
    exact Icc_subset_Icc_right he'
  have hχ := (pearson_from_inversion hS hp hp' hA hB hopen hsub u v r x (hroot η heI) W f
    (fun z b hb => hinv z b (hpair hb))
    (fun z b hb => hmeas z b (hpair hb))
    (fun z b hb => henv z b (hpair hb))
    (fun t ht => ⟨hdens t ht 0 h0, hdens t ht η h1⟩)
    (fun z b hb => hsmooth z b (hseg hb))
    (fun z t ht b hb => hdiff z t ht b (hseg hb))
    (fun z t ht b hb => hbound z t ht b (hseg hb))
    (fun t ht z => le_min (hfloor t ht 0 h0 z) (hfloor t ht η h1 z)) s hsI).1
  obtain ⟨i,j,hi,hj,hd,hpi,hpj⟩ := hpath s hsI η heI
  have hpos (b : ℝ) (hb : b ∈ Icc 0 H) (z : E) : 0 < f s b z :=
    lt_of_lt_of_le (by positivity) (hfloor s hsI b hb z)
  have hf : Density ((law i).map e) (f s 0) := ⟨hpos _ h0, hdens s hsI _ h0, hpi⟩
  have hg : Density ((law j).map e) (f s η) := ⟨hpos _ h1, hdens s hsI _ h1, hpj⟩
  obtain ⟨hL, hL₁, hL₂, hmass, hratio⟩ := raw_ratio e hf hg hχ.1
  refine ⟨i, j, _, hi, hj, hd, hL, hL₁, hL₂, hmass, hratio.trans_le (hχ.2.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η)) (by positivity)

end Calibration.Information
