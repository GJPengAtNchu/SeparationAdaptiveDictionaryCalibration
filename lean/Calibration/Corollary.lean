import Calibration.FixedShift

/-!
# Corollary 5.2 and the joint information scale

The same neighbourhood works for both signs of the perturbation. The
reference law, the gain and the noise are fixed before choosing the path.
The measured and full-grid constructions can be evaluated on the very same
laws, including at any fixed shift outside the local neighbourhood.
-/
noncomputable section
namespace Calibration.Corollary
open MeasureTheory Set Directions Independent Targets Filter Cancellation
open Divergence
open scoped RealInnerProductSpace Topology

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {k n : ℕ}
    {M : Model Θ Ω (k+1) n} {θ : Θ} {g : ℝ}
    {z : ℝ → (Fin (k+1) → ℝ) → Θ}

/-- One common family and rectangle, including both signs and the
information law in resolution and within-dictionary factor separation. -/
def LocalOrders (M : Model Θ Ω (k+1) n) (g : ℝ)
    (z : ℝ → (Fin (k+1) → ℝ) → Θ) (h : Fin (k+1) → ℝ) : Prop :=
  ∃ (x : ℝ → Fin (k+1) → ℝ) (S H a A c C K : ℝ),
    x 0 = h ∧ 0 < S ∧ 0 < H ∧ 0 < a ∧ 0 < A ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧
    ∀ η : ℝ, |η| ≤ H →
      (∀ i, AnalyticAt ℝ (fun b => x b i) η) ∧
      rootPoly (x η) = rootPoly h + Polynomial.C η ∧
      ∀ s ∈ Ioc 0 S,
        let i := z s h
        let j := z s (x η)
        Branches.Geometry M.hm (M.D i) (M.D j) g a A c C s η ∧
        ∀ B : BothBanks.Bank M,
          Sharp B i j (c*a^k/B.C) (Real.sqrt K) (|η| * s^(k+1)) ∧
          Joint M i j (1/B.C^2) (K/(c*a^k)^2)

/-- Transport either chart, b ↦ x b or b ↦ x (−b), to a single set
of comparison constants. The polynomial displacement need not equal b. -/
private theorem side {S H η b s a c K : ℝ} {x : ℝ → Fin (k+1) → ℝ}
    (R : AngularLower.DensityInput (Vec n) M.law M.D M.hn g x S H)
    (hS : 0 < S) (hb : b ∈ Icc 0 H) (hb' : b^2 = η^2)
    (hr : rootPoly (x b) = rootPoly (x 0) + Polynomial.C η)
    (hs : s ∈ Ioc 0 S) (ha : 0 < a) (hc : 0 < c) (hK : 0 < K)
    (hle : pearsonConstant (Vec n) R.A R.B R.d ≤ K)
    {i j : Θ}
    (hρ : c*s*|η| ≤ dist (factorMultiset (M.D i)) (factorMultiset (M.D j)))
    (hΔ : a*s ≤ factorGap M.hm (M.D i))
    (hf : Likelihood.Density ((M.law i).map R.e) (R.f s 0))
    (hq : Likelihood.Density ((M.law j).map R.e) (R.f s b))
    (B : BothBanks.Bank M) :
    Sharp B i j (c*a^k/B.C) (Real.sqrt K) (|η| * s^(k+1)) ∧
    Joint M i j (1/B.C^2) (K/(c*a^k)^2) := by
  obtain ⟨p,q⟩ := Endpoint.upper R hS hb hr s hs
  have hm : pearsonConstant (Vec n) R.A R.B R.d * b^2 * s^(2*(k+1)) ≤
      K * η^2 * s^(2*(k+1)) := by
    rw [hb']
    have := hs.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (by positivity)
  exact rectangle B ha hc hs.1 hK.le hρ hΔ R.e hf hq
    ⟨p.1,p.2.trans hm⟩ ⟨q.1,q.2.trans hm⟩

set_option maxHeartbeats 2000000 in
theorem uniform (hpd : ∀ y, y ≠ 0 → 0 < ⟪y,M.cov θ y⟫)
    (hg : 0 < g) (hz : Realization.Path M θ g z)
    (h : Fin (k+1) → ℝ) (hinj : Function.Injective h) :
    LocalOrders M g z h := by
  obtain ⟨x,S,H,a,A,c,C,hx,hS,hH,ha,hA,hc,hC,hu⟩ :=
    Branches.angular_family M.hm M.hn hg h hinj
  let y := fun b : ℝ => x (-b)
  have hy : y 0 = h := by simp [y,hx]
  have han (b : ℝ) (hb : b ∈ Icc 0 H) :=
    (hu b (by rw [abs_of_nonneg hb.1]; exact hb.2)).1
  have hneg (b : ℝ) (hb : b ∈ Icc 0 H) (i : Fin (k+1)) :
      AnalyticAt ℝ (fun t => y t i) b := by
    have h' := (hu (-b) (by rw [abs_neg,abs_of_nonneg hb.1]; exact hb.2)).1 i
    exact h'.comp (analyticAt_id.neg)
  obtain ⟨T,hT,hTS,R,hR⟩ := Realization.density M θ hpd hz x hS han
  obtain ⟨V,hV,hVS,Q,hQ⟩ := Realization.density M θ hpd hz y hS hneg
  let K := max 1 (max (pearsonConstant (Vec n) R.A R.B R.d)
    (pearsonConstant (Vec n) Q.A Q.B Q.d))
  have hK : 0 < K := lt_max_of_lt_left zero_lt_one
  have h0 : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr hH.le
  refine ⟨x,min T V,H,a,A,c,C,K,hx,lt_min hT hV,hH,ha,hA,hc,hC,hK,?_⟩
  intro η hη
  obtain ⟨ana,root,_,geo⟩ := hu η hη
  refine ⟨ana,by rwa [hx] at root,?_⟩
  intro s hs i j
  have ht : s ∈ Ioc 0 T := ⟨hs.1,le_trans hs.2 (min_le_left _ _)⟩
  have hv : s ∈ Ioc 0 V := ⟨hs.1,le_trans hs.2 (min_le_right _ _)⟩
  have geom : Branches.Geometry M.hm (M.D i) (M.D j) g a A c C s η := by
    dsimp only [i,j]
    rw [(hz s h).1,(hz s (x η)).1]
    simpa only [hx] using geo s ⟨hs.1,ht.2.trans hTS⟩
  refine ⟨geom,?_⟩
  rcases le_total 0 η with he | he
  · have hb : η ∈ Icc 0 H := ⟨he,(abs_of_nonneg he).symm.le.trans hη⟩
    exact side R hT hb rfl root ht ha hc hK
      (le_trans (le_max_left _ _) (le_max_right _ _)) geom.factors.1 geom.gap.1
      (by simpa only [hx] using hR s ht 0 h0) (hR s ht η hb)
  · have hb : -η ∈ Icc 0 H := ⟨neg_nonneg.mpr he,(abs_of_nonpos he).symm.le.trans hη⟩
    have heq : y (-η) = x η := by simp [y]
    have hr : rootPoly (y (-η)) = rootPoly (y 0) + Polynomial.C η := by
      rw [heq,hy,root,hx]
    exact side Q hV hb (neg_sq η) hr hv ha hc hK
      (le_trans (le_max_right _ _) (le_max_right _ _)) geom.factors.1 geom.gap.1
      (by simpa only [hy] using hQ s hv 0 h0) (by simpa only [heq] using hQ s hv (-η) hb)

/-- Positive common limit on the original observation space, independent
of the bank used to witness positivity. -/
def CommonLimit (M : Model Θ Ω (k+1) n) (z : ℝ → (Fin (k+1) → ℝ) → Θ)
    (h y : Fin (k+1) → ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧
    Tendsto (fun s => Pearson.div (M.law (z s h)) (M.law (z s y)) / s^(2*(k+1)))
      (𝓝[>] (0:ℝ)) (𝓝 L) ∧
    Tendsto (fun s => Pearson.div (M.law (z s y)) (M.law (z s h)) / s^(2*(k+1)))
      (𝓝[>] (0:ℝ)) (𝓝 L)

/-- Corollary 5.2. Choose any positive definite admissible noise,
an activation probability at that parameter and any admissible gain.
The local comparison uses a two-sided rectangle. The fixed-shift
conclusion quantifies over every nonzero shift admitting a real
factorization. No simplicity condition is needed on the second list. -/
theorem sharpchi [CompactSpace Θ] (M : Model Θ Ω (k+1) n)
    (hfull : Full.Unrestricted M) (θ : Θ)
    (hpd : ∀ y, y ≠ 0 → 0 < ⟪y,M.cov θ y⟫)
    {g : ℝ} (hg : g ∈ Icc M.g M.G) (h : Fin (k+1) → ℝ) (hinj : Function.Injective h) :
    ∃ z, Realization.Path M θ g z ∧ LocalOrders M g z h ∧
      ∀ (η : ℝ) (y : Fin (k+1) → ℝ), η ≠ 0 →
        rootPoly y = rootPoly h + Polynomial.C η →
        CommonLimit M z h y ∧ ∀ B : BothBanks.Bank M, Fixed B z h y := by
  letI : Nonempty Θ := ⟨θ⟩
  obtain ⟨z,hz⟩ := Realization.exists_path M hfull θ hg
  have hg' := M.hg.trans_le hg.1
  refine ⟨z,hz,uniform hpd hg' hz h hinj,?_⟩
  intro η y hne hr
  have hall := fun B : BothBanks.Bank M => fixed B hpd hg' hz hne hr
  obtain ⟨_,_,_,L,_,_,_,hL,_,hf,hq⟩ := hall (BothBanks.standard M)
  exact ⟨⟨L,hL,hf,hq⟩,hall⟩

end Calibration.Corollary
