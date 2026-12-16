import Calibration.Independent

/-!
# Arbitrary finite sets of direct rows

One row that avoids the two sets of atoms determines the activation
probability stably. The resulting coefficient estimates apply to every
row, including those on which some projections vanish. No row needs to
preserve all cross-dictionary edges for these conclusions.
-/

noncomputable section
namespace Calibration.AnyRow

open MeasureTheory Directions Features Upper Independent Cumulants Matching
open scoped NNReal RealInnerProductSpace
variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {m n q : ℕ}

abbrev Index (m q : ℕ) := Fin q × Fin (2*2^m-1)

def phase (n : ℕ) {m q : ℕ} (c : ℝ) (t : Fin q → ℝ) (i : Index m q) (y : Vec n) :=
  Real.sqrt (2*c*((i.2.val+1 : ℕ) : ℝ)) * ⟪unitRow n (t i.1),y⟫

theorem phase_measurable (n : ℕ) {m q : ℕ} (c : ℝ) (t : Fin q → ℝ) (i : Index m q) :
    Measurable (phase n c t i) :=
  (continuous_const.mul (continuous_const.inner continuous_id)).measurable

def bank (M : Model Θ Ω m n) (c : ℝ) (t : Fin q → ℝ) :=
  population M.law (cosine (phase n (m := m) c t))

variable (M : Model Θ Ω m n) {c : ℝ} {t : Fin q → ℝ}

theorem bank_eq (hc : 0 < c) (θ : Θ) (r : Fin q) (i : Fin (2*2^m-1)) :
    bank M c t θ (r,i) =
      Variance.feature c (atoms (M.p θ) (M.noiseVar θ (unitRow n (t r)))
        (Direct.squares (unitRow n (t r)) (M.D θ))) (i.val+1) :=
  projection_identity (M.law θ)
    (show Measurable (fun y : Vec n => ⟪unitRow n (t r),y⟫) from
      (continuous_const.inner continuous_id).measurable)
    (M.activation θ).1.le (M.activation θ).2.le hc.le _ _ (M.projection θ _) _

theorem bank_continuous (hc : 0 < c) (t : Fin q → ℝ) :
    Continuous (bank M c t) := by
  apply continuous_pi
  rintro ⟨r,i⟩
  simp_rw [bank_eq M hc, Variance.feature, atom_eval]
  apply continuous_finset_sum
  intro s _
  let v := unitRow n (t r)
  have hw : Continuous (fun θ => weight (M.p θ) s) :=
    (M.activation_continuous.pow _).mul ((continuous_const.sub M.activation_continuous).pow _)
  have hd : Continuous (fun θ => (M.noiseVar θ v : ℝ)) :=
    continuous_const.inner (M.covariance_continuous.clm_apply continuous_const)
  have hv : Continuous (fun θ => value (M.noiseVar θ v) (Direct.squares v (M.D θ)) s) := by
    simp only [value, variance, NNReal.coe_add, NNReal.coe_sum]
    apply hd.add
    apply continuous_finset_sum
    intro j _
    exact (continuous_const.inner ((continuous_apply j).comp M.dictionary_continuous)).pow 2
  exact hw.mul (Real.continuous_exp.comp (continuous_const.mul hv).neg)

theorem bank_close (hc : 0 < c) (t : Fin q → ℝ) (θ u : Θ) (r : Fin q) :
    let v := unitRow n (t r)
    Variance.Close (atoms (M.p θ) (M.noiseVar θ v) (Direct.squares v (M.D θ)))
      (atoms (M.p u) (M.noiseVar u v) (Direct.squares v (M.D u))) (2^m) c
      (dist (bank M c t θ) (bank M c t u)) := by
  intro v l hl hl'
  let i : Fin (2*2^m-1) := ⟨l-1, by omega⟩
  have he : i.val + 1 = l := Nat.sub_add_cancel hl
  have h := dist_le_pi_dist (bank M c t θ) (bank M c t u) (r,i)
  rw [Real.dist_eq, bank_eq M hc θ, bank_eq M hc u, he] at h
  exact h

def upperVar := 1 + |M.Λ| + (m:ℝ) * M.G^2

theorem upperVar_pos : 0 < upperVar M := by unfold upperVar; positivity

theorem row_bound (θ : Θ) (v : Vec n) (hv : ‖v‖ = 1) :
    (M.noiseVar θ v : ℝ) + ∑ j, (Direct.squares v (M.D θ) j : ℝ) ≤ upperVar M := by
  apply Direct.variance_bound (β := 0) (G := M.G) _ (M.row_bound θ v hv)
  intro j
  have h := abs_real_inner_le_norm v (M.D θ j)
  rw [hv, one_mul] at h
  refine ⟨sq_nonneg _, ?_⟩
  change ⟪v,M.D θ j⟫^2 ≤ M.G^2
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (M.gains θ j).2) _

theorem scaled (hc : 0 < c) (t : Fin q → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ u r (k : ℕ), 2 ≤ k → k ≤ 2*m+1 →
      let v := unitRow n (t r)
      |A k (M.p θ) * projectedSum v (M.D θ) k - A k (M.p u) * projectedSum v (M.D u) k|
        ≤ C * dist (bank M c t θ) (bank M c t u) := by
  obtain ⟨C,hC,h⟩ := Recurrence.scaled_discrepancy (m := m) hc (upperVar_pos M) (2*m+1)
  refine ⟨C,hC,?_⟩
  intro θ u r k hk hk'
  let v := unitRow n (t r)
  have hv : ‖v‖ = 1 := norm_unitRow (by have := M.hn; omega) _
  let x := fun z : Θ => (⟨M.p z, M.noiseVar z v, Direct.squares v (M.D z),
    M.activation z, row_bound M z v hv⟩ : Recurrence.Direction m (upperVar M))
  exact h (x θ) (x u) _ dist_nonneg (bank_close M hc t θ u r) k hk hk'

variable [Nonempty Θ] [CompactSpace Θ]

theorem activation (hc : 0 < c) (ht : Function.Injective t) (hq : 2*m*(n-1) < q) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ θ u, |M.p u - M.p θ| ≤ H * dist (bank M c t θ) (bank M c t u) := by
  have hn : 0 < n := by have := M.hn; omega
  have hm : 0 < m := by have := M.hm; omega
  letI : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0,hm⟩⟩
  obtain ⟨β,hβ,h⟩ := uniform_bank hn ht (Fin m ⊕ Fin m)
    (by simpa [two_mul] using hq)
  obtain ⟨z,_,hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set Θ).Nonempty) M.activation_continuous.continuousOn
  have hb : 0 < 1-M.p z := sub_pos.mpr (M.activation z).2
  have hf (x : Θ) : 1-M.p z ≤ 1-M.p x := sub_le_sub_left (hmax (Set.mem_univ x)) _
  have hδ : 0 < β^2 * M.g^2 := mul_pos (pow_pos hβ _) (pow_pos M.hg _)
  obtain ⟨H,hH,hu⟩ := Variance.activation_from_radial hc (upperVar_pos M)
    hδ (pow_pos hb m) hb (2^m) (m-1)
  refine ⟨H,hH,fun θ u => ?_⟩
  obtain ⟨r,hr⟩ := h (Sum.elim (M.D θ) (M.D u))
  let v := unitRow n (t r)
  have hv : ‖v‖ = 1 := norm_unitRow hn _
  have valid (x : Θ) (hx : ∀ j, β * ‖M.D x j‖ ≤ |⟪v,M.D x j⟫|) :=
    atom_valid (M.activation x).1.le (M.activation x).2.le (M.noiseVar x v)
      (Direct.squares v (M.D x)) (pow_le_pow_left₀ hb.le (hf x) m)
      (row_bound M x v hv) (fun j => (projected_bounds hv hβ M.hg (M.gains x j) (hx j)).1)
  rw [abs_sub_comm]
  exact hu _ _ (valid θ (fun i => hr (.inl i))) (valid u (fun i => hr (.inr i))) _ _ _
    (hf θ) (hf u) (by rw [Nat.sub_add_cancel hm]; rfl) (by rw [Nat.sub_add_cancel hm]; rfl)
    dist_nonneg (bank_close M hc t θ u r)

/-- Constants are fixed before the parameter pair and row are chosen. -/
theorem all_rows (hc : 0 < c) (ht : Function.Injective t) (hq : 2*m*(n-1) < q) :
    ∃ H C : ℝ, 0 ≤ H ∧ 0 ≤ C ∧
      (∀ θ u, |M.p u - M.p θ| ≤ H * dist (bank M c t θ) (bank M c t u)) ∧
      ∀ θ u r (k : ℕ), 2 ≤ k → k ≤ 2*m+1 →
      let v := unitRow n (t r)
      |A k (M.p θ) * projectedSum v (M.D θ) k - A k (M.p u) * projectedSum v (M.D u) k|
        ≤ C * dist (bank M c t θ) (bank M c t u) := by
  obtain ⟨H,hH,hp⟩ := activation M hc ht hq
  obtain ⟨C,hC,hs⟩ := scaled M hc t
  exact ⟨H,C,hH,hC,hp,hs⟩

end Calibration.AnyRow
