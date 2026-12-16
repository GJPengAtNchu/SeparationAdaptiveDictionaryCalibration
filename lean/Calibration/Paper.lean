import Calibration.Bank
import Calibration.Complexity

/-!
# Entry points for the manuscript

The upper theorem starts with the latent model. The sharp theorem also
requires the density package in AngularLower.Regular. The two statements
are separate so that the analytic hypothesis cannot enter the upper proof.
-/
noncomputable section
namespace Calibration.Paper
open Independent Directions Targets Support Guarantees
variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω]
    [Nonempty Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {m n : ℕ} [NeZero m]

/-- An explicit Q-node subset of the M-node grid. -/
def nodes (m n : ℕ) := Bank.grid (directCount m n) (Bank.count m n)

omit [NeZero m] in
theorem nodes_subset (hm : 1 ≤ m) (i : Fin (Bank.count m n)) :
    ∃ j : Fin (directCount m n), nodes m n i = Bank.grid (directCount m n) (directCount m n) j :=
  ⟨⟨i.val,lt_of_lt_of_le i.isLt (Bank.fits hm n)⟩,rfl⟩

/-- Theorems 2.1 and 2.2, parts (i) and (ii), and both minimax upper bounds.
Holds spells out the samplewise diameter, coverage and pointwise rates. -/
theorem upper (M : Model Θ Ω m n) {c : ℝ} (hc : 0 < c) :
    let t := nodes m n
    Fintype.card (AnyRow.Index m (Bank.count m n)) =
      (2^(m+1)-1)*(4*m*(n-1)+1) ∧
    (∃ H : ℝ, 0 ≤ H ∧ ∀ θ v, |M.p v - M.p θ| ≤
      H * dist (AnyRow.bank M c t θ) (AnyRow.bank M c t v)) ∧
    Bank.Holds M c t (fun θ => factorMultiset (M.D θ)) ∧
    Bank.Holds M c t (fun θ => rayMultiset (M.D θ)) ∧
    Bank.Holds M c t (fun θ => factorSet (M.D θ)) ∧
    Bank.Holds M c t (fun θ => raySet (M.D θ)) :=
  ⟨Bank.cardinality m n, Bank.all_four M hc (Bank.grid_injective _ _)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {α : ℝ}

def RatesAndSizes (M : Model Θ Ω (k+1) n) {Y : Type*} [MetricSpace Y]
    (T : Θ → Y) (α : ℝ) : Prop :=
  let exp := M.experiment zero_lt_one (positive_nodes _).1
  Sharp exp T α ∧ Complexity.Both exp T α

/-- Two-sided rates and least sample sizes for both criteria and all four
targets. The statistical risks range over the full sample. The analytic
input is stronger than merely having an admissible positive definite covariance. -/
theorem sharp (M : Model Θ Ω (k+1) n)
    (hα : 0 < α) (hh : α < 1/2) {g : ℝ} (hg : 0 < g)
    (h : Fin (k+1) → ℝ) (hinj : Function.Injective h)
    (hreg : AngularLower.Regular E M.law M.D M.hn g h) :
    RatesAndSizes M (fun θ => factorMultiset (M.D θ)) α ∧
    RatesAndSizes M (fun θ => rayMultiset (M.D θ)) α ∧
    RatesAndSizes M (fun θ => factorSet (M.D θ)) α ∧
    RatesAndSizes M (fun θ => raySet (M.D θ)) α := by
  let exp := M.experiment zero_lt_one (positive_nodes _).1
  obtain ⟨p,q,r,s⟩ := sharp_all_four exp hα hh hg h hinj hreg
  exact ⟨⟨p, Complexity.from_sharp exp _ _ hα.le p⟩,
    ⟨q, Complexity.from_sharp exp _ _ hα.le q⟩,
    ⟨r, Complexity.from_sharp exp _ _ hα.le r⟩,
    ⟨s, Complexity.from_sharp exp _ _ hα.le s⟩⟩

end Calibration.Paper
