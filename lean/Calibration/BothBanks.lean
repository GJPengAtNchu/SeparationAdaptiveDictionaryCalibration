import Calibration.Independent
import Calibration.Tensor

/-!
# Supplementary full-grid and tensor witnesses for the divergence result

Both constructions work for the same observation laws and the same angular
paths. Only the inverse constants and the list of phases need change.
The number of directions is not minimized here.
-/
noncomputable section
namespace Calibration.BothBanks

open MeasureTheory Directions Independent Upper Targets
variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {k n : ℕ}

/-- The part of the inverse theorem used to control information loss. -/
structure Bank (M : Model Θ Ω (k+1) n) where
  J : Type
  [finite : Fintype J]
  [ne : Nonempty J]
  u : J → Vec n → ℝ
  hu : ∀ j, Measurable (u j)
  C : ℝ
  hC : 0 < C
  inv : Inverse (population M.law (cosine u))
    (fun θ => factorMultiset (M.D θ)) (fun θ => factorGap M.hm (M.D θ)) (k+1) C

attribute [instance] Bank.finite Bank.ne

variable [Nonempty Θ] [CompactSpace Θ] {c : ℝ}

theorem direct_inverse (M : Model Θ Ω (k+1) n)
    {t : Direct.Row (k+1) n → ℝ} (hc : 0 < c) (ht : Function.Injective t) :
    ∃ C : ℝ, 0 < C ∧ Inverse (Direct.bank M.law c t)
      (fun θ => factorMultiset (M.D θ)) (fun θ => factorGap M.hm (M.D θ)) (k+1) C := by
  let X := M.experiment hc ht
  exact Direct.inverse (T := fun θ => factorMultiset (M.D θ))
    (gap := fun θ => factorGap M.hm (M.D θ))
    (isCompact_range M.activation_continuous) (Set.range_nonempty M.p)
    (Set.range_subset_iff.mpr M.activation) (Nat.succ_pos _) (by have := M.hn; omega)
    M.hg hc ht M.gains (fun _ => Set.mem_range_self _) X.noise X.marginals
    zero_le_one (Targets.factor_lift M.D) (fun θ _ _ hne => gap_le M.hm (M.D θ) hne)

/-- The direct construction for any list of distinct nodes. -/
def direct (M : Model Θ Ω (k+1) n) {t : Direct.Row (k+1) n → ℝ}
    (hc : 0 < c) (ht : Function.Injective t) : Bank M where
  J := Direct.Index (k+1) n
  finite := inferInstance
  ne := Direct.index_nonempty _ _
  u := Direct.phase c t
  hu := Direct.phase_measurable c t
  C := (direct_inverse M hc ht).choose
  hC := (direct_inverse M hc ht).choose_spec.1
  inv := (direct_inverse M hc ht).choose_spec.2

/-- One fixed choice, independent of the parameters of the path. -/
def standard (M : Model Θ Ω (k+1) n) : Bank M :=
  direct M zero_lt_one (positive_nodes _).1

theorem tensor_inverse (M : Model Θ Ω (k+1) (n+1))
    {t : TensorBank.Row (k+1) n → ℝ} (hc : 0 < c) (ht : Function.Injective t)
    (hz : ∀ i, 0 < t i) :
    ∃ C : ℝ, 0 < C ∧ Inverse (TensorBank.bank M.law c t)
      (fun θ => factorMultiset (M.D θ)) (fun θ => factorGap M.hm (M.D θ)) (k+1) C := by
  have hmix : TensorBank.Projected M.law t M.D M.p
      (fun θ r => M.noiseVar θ (Tensor.tensorUnit n (k+1) (t r))) :=
    fun θ r => M.projection θ _
  exact TensorBank.inverse (T := fun θ => factorMultiset (M.D θ))
    (gap := fun θ => factorGap M.hm (M.D θ))
    (isCompact_range M.activation_continuous) (Set.range_nonempty M.p)
    (Set.range_subset_iff.mpr M.activation) (Nat.succ_pos _) (by have := M.hn; omega)
    M.hg hc ht hz M.gains (fun _ => Set.mem_range_self _)
    (fun θ r => M.row_bound θ _ (Tensor.tensorUnit_norm n (k+1) (t r))) hmix
    zero_le_one (Targets.factor_lift M.D) (fun θ _ _ hne => gap_le M.hm (M.D θ) hne)

/-- The tensor construction for any list of distinct positive nodes.
The ambient dimension here is n+1, which includes every admissible dimension. -/
def tensor (M : Model Θ Ω (k+1) (n+1)) {t : TensorBank.Row (k+1) n → ℝ}
    (hc : 0 < c) (ht : Function.Injective t) (hz : ∀ i, 0 < t i) : Bank M where
  J := TensorBank.Index (k+1) n
  finite := inferInstance
  ne := by
    have h := Tensor.plenty (m:=k+1) M.hn
    have hr : 0 < (2:ℕ)^(k+1) := by positivity
    exact ⟨⟨⟨0,by omega⟩,⟨0,by omega⟩⟩⟩
  u := TensorBank.phase c t
  hu := TensorBank.phase_measurable c t
  C := (tensor_inverse M hc ht hz).choose
  hC := (tensor_inverse M hc ht hz).choose_spec.1
  inv := (tensor_inverse M hc ht hz).choose_spec.2

end Calibration.BothBanks
