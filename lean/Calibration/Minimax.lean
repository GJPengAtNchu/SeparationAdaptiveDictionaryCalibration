import Calibration.Upper
import Calibration.Product

/-! A statistical reduction for Theorems 2.1 and 2.2.
The model-specific inputs are an inverse estimate and pairs of one-observation
laws on a small rectangle. The theorem chooses all cutoffs uniformly, then
bounds both infima over decisions based on the entire i.i.d. sample. -/
noncomputable section
open MeasureTheory Set Real
open Calibration.Rates Calibration.Testing Calibration.Upper
namespace Calibration.Minimax

variable {Θ Y Ω J : Type*} [MetricSpace Y] [MeasurableSpace Ω]
variable (P : Θ → Measure Ω) (T : Θ → Y) (gap : Θ → ℝ)

/-- Rectangular alternatives in the *single-observation* experiment. -/
def Alternatives (m : ℕ) (a c K s₀ η₀ : ℝ) : Prop :=
  ∀ s η : ℝ, 0 < s → s ≤ s₀ → 0 < η → η ≤ η₀ →
    ∃ (x y : Θ) (L : Ω → ℝ), a*s ≤ gap x ∧ a*s ≤ gap y ∧
      c*s*η ≤ dist (T x) (T y) ∧ (∀ w, 0 ≤ L w) ∧
      Integrable L (P y) ∧ Integrable (fun w => L w ^ 2) (P y) ∧
      (∀ E : Set Ω, MeasurableSet E → (P x).real E = ∫ w in E, L w ∂P y) ∧
      (∫ w, (L w - 1) ^ 2 ∂P y) ≤ K * η^2 * s^(2*m)

abbrev Restricted (Δ : ℝ) := {θ : Θ // Δ ≤ gap θ}

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Θ]
  [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype J] [Nonempty J] [∀ θ, IsProbabilityMeasure (P θ)]

/-- Simultaneous inequalities on a specified rectangle in (Δ,N). -/
def RatesAt (m : ℕ) (Δ₀ : ℝ) (N₀ : ℕ) (l₁ U₁ l₂ U₂ α : ℝ) : Prop :=
      ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ Δ₀ → ∀ N : ℕ, N₀ ≤ N →
        let law := fun θ : Restricted gap Δ => Measure.pi (fun _ : Fin N => P θ.val)
        let target := fun θ : Restricted gap Δ => T θ.val
        Nonempty (Restricted gap Δ) ∧
        pointMinimax law target ∈ Icc (l₁ * rate m N Δ) (U₁ * rate m N Δ) ∧
        diameterMinimax law target α ∈ Icc (l₂ * rate m N Δ) (U₂ * rate m N Δ)

/-- Theorem 2.2(iii) with the quantifiers in manuscript order. Both cutoffs
and both point-risk constants are chosen before the confidence level. -/
def UniformRates (m : ℕ) : Prop :=
  ∃ (Δ₀ : ℝ) (N₀ : ℕ) (l₁ U₁ : ℝ),
    0 < Δ₀ ∧ 0 < N₀ ∧ 0 < l₁ ∧ 0 < U₁ ∧
    ∀ α : ℝ, 0 < α → α < 1/2 →
      ∃ l₂ U₂ : ℝ, 0 < l₂ ∧ 0 < U₂ ∧ RatesAt P T gap m Δ₀ N₀ l₁ U₁ l₂ U₂ α

set_option maxHeartbeats 1500000 in
/-- The separation rectangle uses only geometric data. Evaluate the testing
bound once at a fixed auxiliary level for point risk, and again at the
requested level for honest diameter. -/
theorem sharp_rates_uniform {m : ℕ} {a c C K s₀ η₀ : ℝ}
    (u : J → Ω → ℝ) (hu : ∀ j, Measurable (u j))
    (hm : 0 < m)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (hK : 0 < K) (hs : 0 < s₀) (he : 0 < η₀)
    (hb : Continuous (population P (cosine u))) (hT : Continuous T)
    (hinv : Inverse (population P (cosine u)) T gap m C)
    (hpath : Alternatives P T gap m a c K s₀ η₀) :
    UniformRates P T gap m := by
  let A := max 1 a⁻¹
  have hA : 1 ≤ A := le_max_left _ _
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hA'' : 1 ≤ a*A := by
    have h := mul_le_mul_of_nonneg_left (show a⁻¹ ≤ A from le_max_right _ _) ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at h
  let d := s₀ / (2*A)
  have hd : 0 < d := by unfold d; positivity
  let N₀ := ⌈work m 0 d⌉₊
  have hN₀ : 0 < N₀ := (least_size hm hd 0).1.1
  have levels (α : ℝ) (hα : 0 < α) (hh : α < 1/2) :
      ∃ l₁ l₂ U₁ U₂ : ℝ, 0 < l₁ ∧ 0 < l₂ ∧ 0 < U₁ ∧ 0 < U₂ ∧
        RatesAt P T gap m d N₀ l₁ U₁ l₂ U₂ α := by
    let b := (1-2*α)/2
    have hb' : 0 < b := by unfold b; linarith
    let γ := min (η₀*A^m) (b / √(K/2))
    have hγ : 0 < γ := by unfold γ; positivity
    have hγ' : γ ≤ η₀*A^m := min_le_left _ _
    have hγ'' : K/2 * γ^2 ≤ b^2 := by
      have hroot : 0 < √(K/2) := by positivity
      have hx : γ * √(K/2) ≤ b := (le_div_iff₀ hroot).mp (min_le_right _ _)
      have hpow := pow_le_pow_left₀ (mul_nonneg hγ.le hroot.le) hx 2
      rwa [mul_pow, sq_sqrt (by positivity : (0:ℝ) ≤ K/2), mul_comm] at hpow
    refine ⟨c*γ/A^(m-1)/4, c*γ/A^(m-1)*b,
      pointConstant (Fintype.card J) C, diameterConstant (Fintype.card J) C α,
      by positivity, by positivity, ?_, ?_, ?_⟩
    · unfold pointConstant meanConstant
      positivity
    · unfold diameterConstant meanConstant radiusConstant
      positivity
    intro Δ _ hΔ N hN
    have hn := hN₀.trans_le hN
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
    have hedge : edge m N ≤ d := by
      have h : rate m N 0 ≤ d := (rate_le_iff hm hn' hd).mpr (Nat.ceil_le.mp hN)
      rwa [rate_collision hm hn' (edge_pos m hn').le] at h
    have hsep : Δ ≤ a*s₀ := by
      calc
        _ ≤ d := hΔ
        _ ≤ a*A*d := by simpa using mul_le_mul_of_nonneg_right hA'' hd.le
        _ = a*s₀/2 := by unfold d; field_simp; ring
        _ ≤ _ := by linarith [mul_pos ha hs]
    obtain ⟨x, _, _, hx, _⟩ := hpath s₀ η₀ hs le_rfl he le_rfl
    haveI hne : Nonempty (Restricted gap Δ) := ⟨⟨x,hsep.trans hx⟩⟩
    have hub := cosine_upper P u hu (@Subtype.val Θ (fun θ => Δ ≤ gap θ))
      (fun x => x.property) hm hn' hC.le hα (by linarith) hb hT hinv
    have hlb := Product.minimax_iid (fun x : Restricted gap Δ => P x.val) (fun x => T x.val)
      hm hn hA hA'' hγ hγ' hΔ hedge hc hα.le hh hγ'' (by
        intro s η hs' hs'' he' he'' hsep'
        obtain ⟨x,y,L,hx,hy,hxy⟩ := hpath s η hs' hs'' he' he''
        exact ⟨⟨x,hsep'.trans hx⟩,⟨y,hsep'.trans hy⟩,L,hxy⟩)
    exact ⟨hne, ⟨hlb.1, hub.1⟩, ⟨hlb.2, hub.2⟩⟩

  obtain ⟨l₁,_,U₁,_,hl₁,_,hU₁,_,point⟩ := levels (1/4) (by norm_num) (by norm_num)
  refine ⟨d,N₀,l₁,U₁,hd,hN₀,hl₁,hU₁,?_⟩
  intro α hα hh
  obtain ⟨_,l₂,_,U₂,_,hl₂,_,hU₂,diam⟩ := levels α hα hh
  refine ⟨l₂,U₂,hl₂,hU₂,?_⟩
  intro Δ hΔ hΔ' N hn
  have hp := point Δ hΔ hΔ' N hn
  exact ⟨hp.1,hp.2.1,(diam Δ hΔ hΔ' N hn).2.2⟩

set_option maxHeartbeats 1200000 in
/-- Joint sharp rates, conditional on the two model-specific inputs.
All four constants and both cutoffs are independent of N and Δ.
The separated class restricts the risk and the honesty requirement only. -/
theorem sharp_rates {m : ℕ} {α a c C K s₀ η₀ : ℝ}
    (u : J → Ω → ℝ) (hu : ∀ j, Measurable (u j))
    (hm : 0 < m) (hα : 0 < α) (hh : α < 1/2)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (hK : 0 < K) (hs : 0 < s₀) (he : 0 < η₀)
    (hb : Continuous (population P (cosine u))) (hT : Continuous T)
    (hinv : Inverse (population P (cosine u)) T gap m C)
    (hpath : Alternatives P T gap m a c K s₀ η₀) :
    ∃ (Δ₀ : ℝ) (N₀ : ℕ) (l₁ l₂ U₁ U₂ : ℝ), 0 < Δ₀ ∧ 0 < N₀ ∧
      0 < l₁ ∧ 0 < l₂ ∧ 0 < U₁ ∧ 0 < U₂ ∧
      ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ Δ₀ → ∀ N : ℕ, N₀ ≤ N →
        let law := fun θ : Restricted gap Δ => Measure.pi (fun _ : Fin N => P θ.val)
        let target := fun θ : Restricted gap Δ => T θ.val
        Nonempty (Restricted gap Δ) ∧
        pointMinimax law target ∈ Icc (l₁ * rate m N Δ) (U₁ * rate m N Δ) ∧
        diameterMinimax law target α ∈ Icc (l₂ * rate m N Δ) (U₂ * rate m N Δ) := by
  obtain ⟨d,n,l₁,U₁,hd,hn,hl₁,hU₁,hall⟩ :=
    sharp_rates_uniform P T gap u hu hm ha hc hC hK hs he hb hT hinv hpath
  obtain ⟨l₂,U₂,hl₂,hU₂,hr⟩ := hall α hα hh
  exact ⟨d,n,l₁,l₂,U₁,U₂,hd,hn,hl₁,hl₂,hU₁,hU₂,hr⟩

end Calibration.Minimax
