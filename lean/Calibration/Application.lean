import Calibration.Corollary
import Calibration.Examples

/-!
# Supplementary full-grid and tensor specializations for four shifts

This specialization eliminates both the abstract feature-bank argument and
the requirement to supply a polynomial factorization. The scale remains a
real variable tending to zero. No finite-mesh integration is used.
-/
noncomputable section
namespace Calibration.Application
open Set Directions Independent Cancellation Corollary Examples
open scoped RealInnerProductSpace

theorem design {m : ℕ} {η : ℝ} (h : (m = 2 ∧ η = 0.25) ∨ (m = 3 ∧ η = 0.12) ∨
    (m = 4 ∧ η = 0.06) ∨ (m = 5 ∧ η = 0.025)) : Certified m η := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Examples.two
  · exact Examples.three
  · exact Examples.four
  · exact Examples.five

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] [CompactSpace Θ]
    [Nonempty Θ] {n k : ℕ}

/-- The direct and tensor-bank comparisons share the same parameter
representatives and limiting Pearson divergence. -/
theorem both (M : Model Θ Ω (k+1) (n+1)) (hfull : Full.Unrestricted M)
    (θ : Θ) (hpd : ∀ y, y ≠ 0 → 0 < ⟪y,M.cov θ y⟫) {g : ℝ} (hg : g ∈ Icc M.g M.G)
    {η : ℝ} (hη : Certified (k+1) η)
    {c d : ℝ} {t : Direct.Row (k+1) (n+1) → ℝ} {v : TensorBank.Row (k+1) n → ℝ}
    (hc : 0 < c) (hd : 0 < d) (ht : Function.Injective t)
    (hv : Function.Injective v) (hp : ∀ i, 0 < v i) :
    ∃ z y, Realization.Path M θ g z ∧ StrictMono y ∧
      rootPoly y = rootPoly (grid (k+1)) + Polynomial.C η ∧
      LocalOrders M g z (grid (k+1)) ∧ CommonLimit M z (grid (k+1)) y ∧
      Fixed (BothBanks.direct M hc ht) z (grid (k+1)) y ∧
      Fixed (BothBanks.tensor M hd hv hp) z (grid (k+1)) y := by
  obtain ⟨hne,hgrid,y,hy,hr,_⟩ := hη
  obtain ⟨z,hz,hlocal,all⟩ :=
    sharpchi M hfull θ hpd hg (grid (k+1)) hgrid.injective
  obtain ⟨hl,hb⟩ := all η y hne hr
  exact ⟨z,y,hz,hy,hr,hlocal,hl,hb _,hb _⟩

end Calibration.Application
