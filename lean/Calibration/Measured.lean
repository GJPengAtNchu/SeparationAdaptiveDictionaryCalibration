import Calibration.Application
import Calibration.Hankel

/-!
# The measured rows in Corollary 5.2 and the covariance comparison

The measured Q rows and the M rows of the numerical study apply to
the same two laws. The generic corollary quantifies over every feature
bank satisfying the inverse inequality. Here we supply that witness.
-/
noncomputable section
namespace Calibration.Measured

open MeasureTheory Directions Independent Upper Targets Set Corollary Cancellation Examples
open scoped RealInnerProductSpace

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {k n : ℕ}
    [Nonempty Θ] [CompactSpace Θ] {c : ℝ} {t : Fin (Bank.count (k+1) n) → ℝ}

theorem inverse (M : Model Θ Ω (k+1) n) (hc : 0 < c) (ht : Function.Injective t) :
    ∃ C : ℝ, 0 < C ∧ Inverse (AnyRow.bank M c t)
      (fun θ => factorMultiset (M.D θ)) (fun θ => factorGap M.hm (M.D θ)) (k+1) C := by
  letI : MeasurableSpace Θ := borel _
  letI : BorelSpace Θ := ⟨rfl⟩
  obtain ⟨_,⟨C,hC,hi,_⟩,_⟩ := Bank.all_four M hc ht
  refine ⟨C+1,by positivity,⟨?_,?_⟩⟩
  · intro θ u
    exact (hi.holder θ u).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · intro θ hθ u
    exact (hi.linear θ hθ u).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hθ.le _)) dist_nonneg)

def witness (M : Model Θ Ω (k+1) n) (hc : 0 < c) (ht : Function.Injective t) :
    BothBanks.Bank M where
  J := AnyRow.Index (k+1) (Bank.count (k+1) n)
  finite := inferInstance
  ne := by
    have hm : 0 < Bank.count (k+1) n := Nat.succ_pos _
    have hr : 0 < (2:ℕ)^(k+1) := by positivity
    exact ⟨⟨⟨0,hm⟩,⟨0,by omega⟩⟩⟩
  u := AnyRow.phase n (m:=k+1) c t
  hu := AnyRow.phase_measurable n c t
  C := (inverse M hc ht).choose
  hC := (inverse M hc ht).choose_spec.1
  inv := (inverse M hc ht).choose_spec.2

/-- Any injective list of Q nodes, and the full numerical grid at the
same radial scale. LocalOrders provides the uniform statement for both. -/
theorem comparison (M : Model Θ Ω (k+1) n) (hfull : Full.Unrestricted M)
    (θ : Θ) (hpd : ∀ y, y ≠ 0 → 0 < ⟪y,M.cov θ y⟫) {g : ℝ} (hg : g ∈ Icc M.g M.G)
    {η : ℝ} (hη : Certified (k+1) η) (hc : 0 < c) (ht : Function.Injective t) :
    let M' := directCount (k+1) n
    ∃ z y, Realization.Path M θ g z ∧ StrictMono y ∧
      rootPoly y = rootPoly (grid (k+1)) + Polynomial.C η ∧
      LocalOrders M g z (grid (k+1)) ∧ CommonLimit M z (grid (k+1)) y ∧
      Fixed (witness M hc ht) z (grid (k+1)) y ∧
      Fixed (BothBanks.direct M hc (Bank.grid_injective M' M')) z (grid (k+1)) y := by
  intro M'
  obtain ⟨hne,hgrid,y,hy,hr,_⟩ := hη
  obtain ⟨z,hz,hlocal,all⟩ :=
    sharpchi M hfull θ hpd hg (grid (k+1)) hgrid.injective
  obtain ⟨hl,hb⟩ := all η y hne hr
  exact ⟨z,y,hz,hy,hr,hlocal,hl,hb _,hb _⟩

end Calibration.Measured
