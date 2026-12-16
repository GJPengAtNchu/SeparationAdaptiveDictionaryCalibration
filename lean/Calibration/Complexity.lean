import Calibration.Guarantees
import Calibration.Monotone
import Calibration.Sample

/-! Section 5, eq:sep-sample-complexity. The same statement applies to
both actual minimax losses on restricted classes. -/
noncomputable section
namespace Calibration.Complexity
open MeasureTheory Testing Guarantees Rates Upper Minimax Targets Support
variable {Θ Y : Type*} [TopologicalSpace Θ] [MetricSpace Y] {m n : ℕ}
    [NeZero m] (M : Experiment Θ m n) (T : Θ → Y) (α : ℝ)

def Law (δ : ℝ) (N : ℕ) (θ : Restricted (gap M) δ) := observations M N θ.val

def error (δ : ℝ) (N : ℕ) :=
  letI : MeasurableSpace (Set.range T) := borel _
  pointMinimax (Law M δ N) (fun θ => inRange T θ.val)

def diameter (δ : ℝ) (N : ℕ) :=
  diameterMinimax (Law M δ N) (fun θ => inRange T θ.val) α

def Uniform (m : ℕ) (D : ℝ) (R : ℝ → ℕ → ℝ) : Prop :=
  ∃ t₀ c C : ℝ, 0 < t₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ δ ∈ Set.Icc 0 D, ∀ τ ∈ Set.Ioc 0 t₀, ∃ k : ℕ,
      IsLeast {n : ℕ | 0 < n ∧ R δ n ≤ τ} k ∧
      c * work m δ τ ≤ k ∧ (k : ℝ) ≤ C * work m δ τ

def Both : Prop :=
  ∃ D > 0, Uniform m D (error M T) ∧ Uniform m D (diameter M T α)

theorem from_sharp (hα : 0 ≤ α) (h : Sharp M T α) : Both M T α := by
  letI : MeasurableSpace (Set.range T) := borel _
  letI : BorelSpace (Set.range T) := ⟨rfl⟩
  obtain ⟨D,n₀,a,b,A,B,hD,hn,ha,hb,hA,hB,hr⟩ := h
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨D, hD, Sample.complexity _ hm hn hD ha hA ?_ ?_,
    Sample.complexity _ hm hn hD hb hB ?_ ?_⟩
  · intro δ hd
    haveI := (hr δ hd.1 hd.2 n₀ le_rfl).1
    let P := fun θ : Restricted (gap M) δ => M.law θ.val
    letI : ∀ θ, IsProbabilityMeasure (P θ) := fun θ => M.probability θ.val
    exact Monotone.point_antitone P (fun θ => inRange T θ.val)
  · exact fun δ hd N hN => (hr δ hd.1 hd.2 N hN).2.1
  · intro δ hd
    let P := fun θ : Restricted (gap M) δ => M.law θ.val
    letI : ∀ θ, IsProbabilityMeasure (P θ) := fun θ => M.probability θ.val
    exact Monotone.diameter_antitone P (fun θ => inRange T θ.val) hα
  · exact fun δ hd N hN => (hr δ hd.1 hd.2 N hN).2.2

variable [Nonempty Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- Minimax sample complexity under the same analytic input as sharp_all_four. -/
theorem all_four (M' : Experiment Θ (k+1) n)
    (hα : 0 < α) (hh : α < 1/2) {g : ℝ} (hg : 0 < g)
    (h : Fin (k+1) → ℝ) (hinj : Function.Injective h)
    (hreg : AngularLower.Regular E M'.law M'.D M'.hn g h) :
    Both M' (fun θ => factorMultiset (M'.D θ)) α ∧
    Both M' (fun θ => rayMultiset (M'.D θ)) α ∧
    Both M' (fun θ => factorSet (M'.D θ)) α ∧
    Both M' (fun θ => raySet (M'.D θ)) α := by
  obtain ⟨p,q,r,s⟩ := sharp_all_four M' hα hh hg h hinj hreg
  exact ⟨from_sharp M' _ _ hα.le p, from_sharp M' _ _ hα.le q,
    from_sharp M' _ _ hα.le r, from_sharp M' _ _ hα.le s⟩
end Calibration.Complexity
