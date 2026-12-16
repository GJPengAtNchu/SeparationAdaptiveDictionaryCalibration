import Calibration.Targets
import Calibration.Metrics
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Factor and ray support targets

Repeated atoms are discarded by taking the range of a nonempty finite list.
The metric is the Hausdorff distance on nonempty compact subsets. The
`inRange` map allows procedures to use exactly the attainable target space,
as in Section 2.3, while preserving the comparison with factor matching.
-/

noncomputable section
namespace Calibration.Support
open Calibration.Directions Calibration.Metrics TopologicalSpace

variable {Θ E : Type*} [MetricSpace E] {m n : ℕ}

def inRange (T : Θ → E) (θ : Θ) : Set.range T := ⟨T θ, Set.mem_range_self θ⟩

theorem inRange_dist (T : Θ → E) (θ u : Θ) :
    dist (inRange T θ) (inRange T u) = dist (T θ) (T u) := rfl

theorem continuous_inRange [TopologicalSpace Θ] (T : Θ → E) (hT : Continuous T) :
    Continuous (inRange T) := hT.subtype_mk _

theorem compact_range [TopologicalSpace Θ] [CompactSpace Θ] (T : Θ → E)
    (hT : Continuous T) : CompactSpace (Set.range T) :=
  isCompact_iff_compactSpace.mp (isCompact_range hT)

variable [NeZero m]

def asSet (x : Fin m → E) : NonemptyCompacts E :=
  ⟨⟨Set.range x, (Set.finite_range x).isCompact⟩, Set.range_nonempty x⟩

theorem asSet_dist (x y : Fin m → E) : dist (asSet x) (asSet y) = setLoss x y := rfl

theorem asSet_match (x y : Fin m → E) (π : Equiv.Perm (Fin m)) (R : ℝ)
    (h : ∀ i, dist (x i) (y (π i)) ≤ R) : dist (asSet x) (asSet y) ≤ R :=
  (set_le x y).trans (match_le π h)

theorem asSet_lipschitz : LipschitzWith 1 (asSet (m := m) (E := E)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  exact asSet_match x y (Equiv.refl _) _ (dist_le_pi_dist x y)

def factorSet (D : Fin m → Vec n) := asSet (factor ∘ D)
def raySet (D : Fin m → Vec n) := asSet (ray ∘ D)

theorem factor_lift (D : Θ → Fin m → Vec n) (θ u : Θ)
    (π : Equiv.Perm (Fin m)) (R : ℝ)
    (h : ∀ j, dist (factor (D θ j)) (factor (D u (π j))) ≤ R) :
    dist (factorSet (D θ)) (factorSet (D u)) ≤ 1 * R := by
  rw [one_mul]
  exact asSet_match _ _ π R h

theorem ray_lift {g : ℝ} (hg : 0 < g) (D : Θ → Fin m → Vec n)
    (hD : ∀ θ j, g ≤ ‖D θ j‖) (θ u : Θ)
    (π : Equiv.Perm (Fin m)) (R : ℝ)
    (h : ∀ j, dist (factor (D θ j)) (factor (D u (π j))) ≤ R) :
    dist (raySet (D θ)) (raySet (D u)) ≤ ((Real.sqrt 2)⁻¹ * (2/g^2)) * R := by
  refine asSet_match _ _ π _ (fun j => ?_)
  exact (ray_le hg (hD θ j) (hD u (π j))).trans
    (mul_le_mul_of_nonneg_left (h j) (by positivity))

theorem factor_lower (D D' : Fin m → Vec n) (i : Fin m) (R : ℝ)
    (h : ∀ j, R ≤ dist (factor (D i)) (factor (D' j))) :
    R ≤ dist (factorSet D) (factorSet D') := set_lower i h

theorem ray_lower (D D' : Fin m → Vec n) (i : Fin m) (R : ℝ)
    (h : ∀ j, R ≤ dist (ray (D i)) (ray (D' j))) :
    R ≤ dist (raySet D) (raySet D') := set_lower i h

variable [TopologicalSpace Θ] {D : Θ → Fin m → Vec n}

theorem factor_set_continuous (hD : Continuous D) :
    Continuous (fun θ => factorSet (D θ)) :=
  asSet_lipschitz.continuous.comp (continuous_pi fun i =>
    Targets.continuous_factor.comp ((continuous_apply i).comp hD))

theorem ray_set_continuous (hD : Continuous D) (hne : ∀ θ i, 0 < ‖D θ i‖) :
    Continuous (fun θ => raySet (D θ)) :=
  asSet_lipschitz.continuous.comp (continuous_pi fun i =>
    Targets.continuous_ray ((continuous_apply i).comp hD) (fun θ => hne θ i))

end Calibration.Support
