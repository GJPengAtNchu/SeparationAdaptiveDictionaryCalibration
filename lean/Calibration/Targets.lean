import Calibration.Metrics
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! A metric space for unordered lists of fixed size with multiplicities.
The quotient identifies two lists precisely when a permutation takes one to
the other. The projection to this space is 1-Lipschitz in the sup metric. -/
noncomputable section
namespace Calibration.Targets
open Calibration.Metrics Calibration.Directions

variable {m n : ℕ} {E Θ : Type*}

theorem continuous_factor : Continuous (factor (n:=n)) := by
  have hc (i : Fin n) : Continuous (fun x : Vec n => x i) :=
    (continuous_apply i).comp (PiLp.continuous_equiv 2 _)
  exact (PiLp.continuous_equiv_symm 2 _).comp
    (continuous_pi fun ij => (hc ij.1).mul (hc ij.2))

theorem continuous_ray [TopologicalSpace Θ] {x : Θ → Vec n} (hx : Continuous x)
    (hne : ∀ t, 0 < ‖x t‖) : Continuous fun t => ray (x t) := by
  have hi : Continuous fun t => (‖x t‖ ^ 2)⁻¹ :=
    (hx.norm.pow 2).inv₀ (fun t => (pow_pos (hne t) _).ne')
  exact continuous_const.smul (hi.smul (continuous_factor.comp hx))

/-- A wrapper to keep the ordinary sup metric on the original function space. -/
structure Tuples (m : ℕ) (E : Type*) where
  entries : Fin m → E

variable [NeZero m]

section Pseudo
variable [PseudoMetricSpace E]

theorem self_zero (A : Fin m → E) : multisetLoss A A = 0 := by
  refine le_antisymm (match_le (Equiv.refl _) fun i => (dist_self (A i)).le) ?_
  obtain ⟨π,h⟩ := optimal (fun i j => dist (A i) (A j))
  obtain ⟨i⟩ := inferInstanceAs (Nonempty (Fin m))
  exact dist_nonneg.trans (h i)

private theorem symm_le (A B : Fin m → E) : multisetLoss A B ≤ multisetLoss B A := by
  obtain ⟨π,h⟩ := optimal (fun i j => dist (B i) (A j))
  refine match_le π.symm fun i => ?_
  rw [dist_comm]
  simpa only [Equiv.apply_symm_apply] using h (π.symm i)

theorem triangle (A B C : Fin m → E) :
    multisetLoss A C ≤ multisetLoss A B + multisetLoss B C := by
  obtain ⟨π,h⟩ := optimal (fun i j => dist (A i) (B j))
  obtain ⟨σ,k⟩ := optimal (fun i j => dist (B i) (C j))
  exact match_le (π.trans σ) fun i =>
    (dist_triangle _ (B (π i)) _).trans (add_le_add (h i) (k (π i)))

instance : PseudoMetricSpace (Tuples m E) where
  dist x y := multisetLoss x.entries y.entries
  dist_self x := self_zero x.entries
  dist_comm x y := le_antisymm (symm_le x.entries y.entries) (symm_le y.entries x.entries)
  dist_triangle x y z := triangle x.entries y.entries z.entries

abbrev MultisetTarget (m : ℕ) [NeZero m] (E : Type*) [PseudoMetricSpace E] :=
  SeparationQuotient (Tuples m E)

def multisetTarget (A : Fin m → E) : MultisetTarget m E :=
  SeparationQuotient.mk (Tuples.mk A)

theorem multiset_dist (A B : Fin m → E) :
    dist (multisetTarget A) (multisetTarget B) = multisetLoss A B :=
  SeparationQuotient.dist_mk (Tuples.mk A) (Tuples.mk B)

theorem projection_lipschitz : LipschitzWith 1 (multisetTarget (m:=m) (E:=E)) := by
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  rw [multiset_dist, NNReal.coe_one, one_mul]
  exact match_le (Equiv.refl _) (fun i => dist_le_pi_dist A B i)

theorem continuous_multiset : Continuous (multisetTarget (m:=m) (E:=E)) :=
  projection_lipschitz.continuous

end Pseudo

/-- The zero-distance quotient removes column permutations exactly. -/
theorem multiset_eq_iff [MetricSpace E] (A B : Fin m → E) :
    multisetTarget A = multisetTarget B ↔ ∃ π : Equiv.Perm (Fin m), ∀ i, A i = B (π i) := by
  rw [← dist_eq_zero, multiset_dist]
  constructor
  · intro h
    obtain ⟨π,hπ⟩ := optimal (fun i j => dist (A i) (B j))
    exact ⟨π, fun i => dist_eq_zero.mp (le_antisymm ((hπ i).trans_eq h) dist_nonneg)⟩
  · rintro ⟨π,hπ⟩
    refine le_antisymm (match_le π fun i => (dist_eq_zero.mpr (hπ i)).le) ?_
    rw [← multiset_dist]
    exact dist_nonneg

variable [TopologicalSpace Θ] {D : Θ → Fin m → Vec n}

theorem factor_multiset_continuous (hD : Continuous D) :
    Continuous (fun θ => multisetTarget (factor ∘ D θ)) :=
  continuous_multiset.comp (continuous_pi fun i =>
    continuous_factor.comp ((continuous_apply i).comp hD))

theorem ray_multiset_continuous (hD : Continuous D) (hne : ∀ θ i, 0 < ‖D θ i‖) :
    Continuous (fun θ => multisetTarget (ray ∘ D θ)) :=
  continuous_multiset.comp (continuous_pi fun i =>
    continuous_ray ((continuous_apply i).comp hD) (fun θ => hne θ i))

def factorMultiset (D : Fin m → Vec n) := multisetTarget (factor ∘ D)
def rayMultiset (D : Fin m → Vec n) := multisetTarget (ray ∘ D)

omit [TopologicalSpace Θ] in
theorem factor_lift (D : Θ → Fin m → Vec n) (θ u : Θ)
    (π : Equiv.Perm (Fin m)) (R : ℝ)
    (h : ∀ i, dist (factor (D θ i)) (factor (D u (π i))) ≤ R) :
    dist (factorMultiset (D θ)) (factorMultiset (D u)) ≤ 1 * R := by
  rw [factorMultiset, factorMultiset, multiset_dist, one_mul]
  exact match_le π h

omit [TopologicalSpace Θ] in
theorem ray_lift {g : ℝ} (hg : 0 < g) (D : Θ → Fin m → Vec n)
    (hD : ∀ θ j, g ≤ ‖D θ j‖) (θ u : Θ)
    (π : Equiv.Perm (Fin m)) (R : ℝ)
    (h : ∀ j, dist (factor (D θ j)) (factor (D u (π j))) ≤ R) :
    dist (rayMultiset (D θ)) (rayMultiset (D u)) ≤ ((Real.sqrt 2)⁻¹ * (2/g^2)) * R := by
  rw [rayMultiset, rayMultiset, multiset_dist]
  exact (ray_bottleneck hg (hD θ) (hD u)).trans
    (mul_le_mul_of_nonneg_left (match_le π h) (by positivity))

/-- A single factor retains its atom modulo the global sign. -/
theorem factor_eq_iff {x y : Vec n} {g : ℝ} (hg : 0 < g) (hx : g ≤ ‖x‖) (hy : g ≤ ‖y‖) :
    factor x = factor y ↔ x = y ∨ x = -y := by
  constructor
  · intro he
    have h := signed_lower hg hx hy
    rw [he,dist_self] at h
    have hv := nonpos_of_mul_nonpos_right h hg
    rcases min_le_iff.mp hv with hv | hv
    · exact Or.inl (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))))
    · exact Or.inr (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))))
  · rintro (rfl | rfl)
    · rfl
    · apply PiLp.ext
      intro p
      change (-y p.1) * (-y p.2) = y p.1 * y p.2
      rw [neg_mul_neg]

/-- No equivalence beyond independent signs and a permutation is introduced. -/
theorem factor_multiset_eq_iff {A B : Fin m → Vec n} {g : ℝ} (hg : 0 < g)
    (ha : ∀ i, g ≤ ‖A i‖) (hb : ∀ j, g ≤ ‖B j‖) :
    factorMultiset A = factorMultiset B ↔
    ∃ π : Equiv.Perm (Fin m), ∀ i, A i = B (π i) ∨ A i = -B (π i) := by
  rw [factorMultiset, factorMultiset, multiset_eq_iff]
  exact exists_congr fun π => forall_congr' fun i => factor_eq_iff hg (ha i) (hb (π i))

section Gap
open Finset
private theorem two_indices (hm : 2 ≤ m) : (univ : Finset (Fin m)).offDiag.Nonempty :=
  ⟨(⟨0,by omega⟩, ⟨1,by omega⟩), mem_offDiag.mpr ⟨mem_univ _,mem_univ _,by simp⟩⟩

def factorGap (hm : 2 ≤ m) (D : Fin m → Vec n) :=
  (univ : Finset (Fin m)).offDiag.inf' (two_indices hm)
    fun ij => dist (factor (D ij.1)) (factor (D ij.2))

theorem le_gap (hm : 2 ≤ m) (D : Fin m → Vec n) {r : ℝ} :
    r ≤ factorGap hm D ↔ ∀ i j, i ≠ j → r ≤ dist (factor (D i)) (factor (D j)) := by
  simp [factorGap, le_inf'_iff, mem_offDiag]

theorem gap_le (hm : 2 ≤ m) (D : Fin m → Vec n) {i j : Fin m} (hij : i ≠ j) :
    factorGap hm D ≤ dist (factor (D i)) (factor (D j)) :=
  (le_gap hm D).mp le_rfl i j hij

theorem gap_nonneg (hm : 2 ≤ m) (D : Fin m → Vec n) : 0 ≤ factorGap hm D :=
  (le_gap hm D).mpr fun _ _ _ => dist_nonneg

theorem continuous_gap (hm : 2 ≤ m) : Continuous (factorGap (n:=n) hm) := by
  unfold factorGap
  have h (ij : Fin m × Fin m) :
      Continuous (fun x : Fin m → Vec n => dist (factor (x ij.1)) (factor (x ij.2))) :=
    (continuous_factor.comp (continuous_apply ij.1)).dist (continuous_factor.comp (continuous_apply ij.2))
  exact Continuous.finset_inf'_apply (L := ℝ) (X := Fin m → Vec n)
    (f := fun (ij : Fin m × Fin m) (x : Fin m → Vec n) => dist (factor (x ij.1)) (factor (x ij.2)))
    (two_indices hm) (fun ij _ => h ij)

theorem compact_class [CompactSpace Θ] (hm : 2 ≤ m) (hD : Continuous D) (Δ : ℝ) :
    IsCompact {θ | Δ ≤ factorGap hm (D θ)} :=
  (isClosed_le continuous_const ((continuous_gap hm).comp hD)).isCompact

end Gap

end Calibration.Targets
