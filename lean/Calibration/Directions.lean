import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Lattice
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped RealInnerProductSpace

/-! Section 3.2. A Vandermonde bank with one direction simultaneously informative
for every atom and every cross pair. Compactness supplies a uniform positive
constant after excluding exact zeros. Factors are flattened into a Euclidean
space indexed by two coordinates, so their distance is the Frobenius one. -/
noncomputable section
namespace Calibration.Directions
variable {n m q : ℕ}

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Factors (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

def factor (x : Vec n) : Factors n :=
  (WithLp.equiv 2 _).symm fun ij => x ij.1 * x ij.2

def row (n : ℕ) (s : ℝ) : Vec n :=
  (WithLp.equiv 2 _).symm fun i : Fin n => s ^ i.val

def unitRow (n : ℕ) (s : ℝ) : Vec n := ‖row n s‖⁻¹ • row n s

theorem row_ne (hn : 0 < n) (s : ℝ) : row n s ≠ 0 := by
  intro h
  have hh := congrArg (fun x : Vec n => x ⟨0, hn⟩) h
  change s ^ (0 : ℕ) = (0 : ℝ) at hh
  simp at hh

theorem norm_unitRow (hn : 0 < n) (s : ℝ) : ‖unitRow n s‖ = 1 := by
  rw [unitRow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (row_ne hn s))]

theorem inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change y i * x i = x i * y i
  exact mul_comm _ _

open Finset

/-- Each nonzero vector annihilates at most n−1 of the Vandermonde rows. -/
theorem zero_count (hn : 0 < n) {t : Fin q → ℝ} (ht : Function.Injective t)
    {x : Vec n} (hx : x ≠ 0) :
    #{i | ⟪unitRow n (t i), x⟫ = 0} ≤ n-1 := by
  classical
  by_contra! h
  obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq (show n ≤
      #{i | ⟪unitRow n (t i), x⟫ = 0} by omega)
  let e := (equivFinOfCardEq hcard).symm
  have hf : Function.Injective (fun j : Fin n => t (e j).val) :=
    ht.comp (Subtype.val_injective.comp e.injective)
  apply hx
  have hh : (fun i : Fin n => x i) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf
    intro j
    have hzero := (mem_filter.mp (hsub (e j).property)).2
    rw [unitRow, real_inner_smul_left, mul_eq_zero] at hzero
    have h' := hzero.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (row_ne hn _)))
    rw [inner_eq_sum] at h'
    exact h'
  exact PiLp.ext fun i => congrFun hh i

theorem avoids_zeros (hn : 0 < n) {t : Fin q → ℝ} (ht : Function.Injective t)
    {ι : Type*} [Fintype ι] (hcount : Fintype.card ι * (n-1) < q)
    (Z : ι → Vec n) (hz : ∀ j, Z j ≠ 0) :
    ∃ i, ∀ j, ⟪unitRow n (t i), Z j⟫ ≠ 0 := by
  classical
  let bad : ι → Finset (Fin q) := fun j => {i | ⟪unitRow n (t i), Z j⟫ = 0}
  have hcard : #(univ.biUnion bad) < #(univ : Finset (Fin q)) := by
    calc
      _ ≤ ∑ j, #(bad j) := card_biUnion_le
      _ ≤ ∑ _j : ι, (n-1) := sum_le_sum fun j _ => zero_count hn ht (hz j)
      _ < _ := by simpa using hcount
  obtain ⟨i, _, hi⟩ := exists_mem_not_mem_of_card_lt_card hcard
  exact ⟨i, fun j hj => hi (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)⟩

/-- The lower constant is independent of the collection of test vectors.
Allowing zero vectors here handles all coincidences and sign flips. -/
theorem uniform_bank (hn : 0 < n) {t : Fin q → ℝ} (ht : Function.Injective t)
    (ι : Type*) [Fintype ι] [Nonempty ι] (hcount : Fintype.card ι * (n-1) < q) :
    ∃ β : ℝ, 0 < β ∧ ∀ Z : ι → Vec n, ∃ i, ∀ j, β * ‖Z j‖ ≤ |⟪unitRow n (t i), Z j⟫| := by
  classical
  let S := Metric.sphere (0 : Vec n) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let u : S := ⟨unitRow n 1, by rw [Metric.mem_sphere, dist_zero_right, norm_unitRow hn]⟩
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let val := fun (i : Fin q) (j : ι) (Z : ι → S) => |⟪unitRow n (t i), (Z j).val⟫|
  let score := fun (i : Fin q) (Z : ι → S) => univ.inf' univ_nonempty (fun j => val i j Z)
  let best := fun Z : ι → S => univ.sup' univ_nonempty (fun i => score i Z)
  have hcont : Continuous best := by
    apply Continuous.finset_sup'_apply (f := score)
    intro i _
    apply Continuous.finset_inf'_apply (f := val i)
    intro j _
    exact (continuous_const.inner (continuous_subtype_val.comp (continuous_apply j))).abs
  obtain ⟨Y, _, hy⟩ := isCompact_univ.exists_isMinOn
    (Set.nonempty_of_mem (Set.mem_univ (fun _ : ι => u))) hcont.continuousOn
  refine ⟨best Y, ?_, ?_⟩
  · have hy' (j : ι) : (Y j).val ≠ 0 := by
      have h : (Y j).val ∈ Metric.sphere (0 : Vec n) 1 := (Y j).property
      rw [Metric.mem_sphere, dist_zero_right] at h
      exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
    obtain ⟨i, hi⟩ := avoids_zeros hn ht hcount (fun j => (Y j).val) hy'
    exact (lt_sup'_iff _).mpr ⟨i, mem_univ _, (lt_inf'_iff _).mpr fun j _ => abs_pos.mpr (hi j)⟩
  · intro Z
    let normalize : ι → S := fun j => if h : Z j = 0 then u else
      ⟨‖Z j‖⁻¹ • Z j, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    obtain ⟨i, _, he⟩ := exists_mem_eq_sup' univ_nonempty (fun i => score i normalize)
    have hbest : best Y ≤ best normalize := hy (Set.mem_univ normalize)
    unfold best at hbest
    rw [he] at hbest
    refine ⟨i, fun j => ?_⟩
    have hj : best Y ≤ |⟪unitRow n (t i), (normalize j).val⟫| :=
      hbest.trans (inf'_le (fun j => val i j normalize) (mem_univ j))
    by_cases h : Z j = 0
    · simp [h]
    · simp only [normalize, dif_neg h, real_inner_smul_right, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hj
      rw [mul_comm]
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hj

/-- Frobenius inner product of two unnormalized rank-one factors. -/
theorem factor_inner (x y : Vec n) : ⟪factor x, factor y⟫ = ⟪x,y⟫ ^ 2 := by
  rw [inner_eq_sum, inner_eq_sum, Fintype.sum_prod_type, sq, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change x i * x j * (y i * y j) = x i * y i * (x j * y j)
  ring

theorem factor_norm (x : Vec n) : ‖factor x‖ = ‖x‖ ^ 2 := by
  have h := factor_inner x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp h

theorem factor_sq (x y : Vec n) :
    dist (factor x) (factor y) ^ 2 = ‖x‖ ^ 4 - 2 * ⟪x,y⟫ ^ 2 + ‖y‖ ^ 4 := by
  rw [dist_eq_norm, norm_sub_sq_real, factor_norm, factor_norm, factor_inner]
  ring

theorem factor_le (x y : Vec n) :
    dist (factor x) (factor y) ≤ ‖x-y‖ * ‖x+y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [factor_sq, mul_pow, norm_sub_sq_real, norm_add_sq_real]
  have h := real_inner_mul_inner_self_le x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith only [h]

/-- Equation eq:alledges from the directional bounds for sum and difference. -/
theorem edge (x y v : Vec n) {β : ℝ} (hβ : 0 < β)
    (h₁ : β * ‖x-y‖ ≤ |⟪v,x-y⟫|) (h₂ : β * ‖x+y‖ ≤ |⟪v,x+y⟫|) :
    β^2 * dist (factor x) (factor y) ≤ |⟪v,x⟫^2 - ⟪v,y⟫^2| := by
  calc
    _ ≤ β^2 * (‖x-y‖ * ‖x+y‖) := mul_le_mul_of_nonneg_left (factor_le _ _) (sq_nonneg _)
    _ = (β * ‖x-y‖) * (β * ‖x+y‖) := by ring
    _ ≤ |⟪v,x-y⟫| * |⟪v,x+y⟫| := mul_le_mul h₁ h₂ (by positivity) (abs_nonneg _)
    _ = _ := by rw [← abs_mul, inner_sub_right, inner_add_right]; congr 1; ring

/-- The four types of test vectors, including zero vectors for coincident factors. -/
abbrev Tests (m : ℕ) := (Fin m ⊕ Fin m) ⊕ ((Fin m × Fin m) ⊕ (Fin m × Fin m))

def directCount (m n : ℕ) := 2*m*(m+1)*(n-1)+1

theorem tests_card (m : ℕ) : Fintype.card (Tests m) = 2*m*(m+1) := by
  simp [Tests]
  ring

theorem projected_bounds {x v : Vec n} {β g G : ℝ}
    (hv : ‖v‖ = 1) (hβ : 0 < β) (hg : 0 < g) (hx : ‖x‖ ∈ Set.Icc g G)
    (hx' : β * ‖x‖ ≤ |⟪v,x⟫|) :
    ⟪v,x⟫^2 ∈ Set.Icc (β^2 * g^2) (G^2) := by
  rw [← sq_abs ⟪v,x⟫, ← mul_pow]
  have h := abs_real_inner_le_norm v x
  rw [hv, one_mul] at h
  exact ⟨pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hx.1 hβ.le).trans hx') _,
    pow_le_pow_left₀ (abs_nonneg _) (h.trans hx.2) _⟩

/-- The direct bank of eq:frame. The constant precedes both dictionaries
in the quantifier order. No rank or within-dictionary separation is needed. -/
theorem direct_bank (hn : 0 < n) (hm : 0 < m)
    {t : Fin (directCount m n) → ℝ} (ht : Function.Injective t) :
    ∃ β : ℝ, 0 < β ∧ ∀ (g G : ℝ), 0 < g → ∀ D D' : Fin m → Vec n,
      (∀ i, ‖D i‖ ∈ Set.Icc g G) → (∀ i, ‖D' i‖ ∈ Set.Icc g G) →
      ∃ r : Fin (directCount m n),
        let v := unitRow n (t r)
        ‖v‖ = 1 ∧
        (∀ i, ⟪v,D i⟫^2 ∈ Set.Icc (β^2*g^2) (G^2)) ∧
        (∀ i, ⟪v,D' i⟫^2 ∈ Set.Icc (β^2*g^2) (G^2)) ∧
        ∀ i j, β^2 * dist (factor (D i)) (factor (D' j)) ≤
          |⟪v,D i⟫^2 - ⟪v,D' j⟫^2| := by
  letI : Nonempty (Tests m) := ⟨.inl (.inl ⟨0,hm⟩)⟩
  obtain ⟨β, hβ, h⟩ := uniform_bank hn ht (Tests m)
    (by rw [tests_card, directCount]; exact Nat.lt_succ_self _)
  refine ⟨β, hβ, fun g G hg D D' hD hD' => ?_⟩
  let Z : Tests m → Vec n := Sum.elim (Sum.elim D D')
    (Sum.elim (fun ij => D ij.1 - D' ij.2) (fun ij => D ij.1 + D' ij.2))
  obtain ⟨r, hr⟩ := h Z
  have hv := norm_unitRow hn (t r)
  exact ⟨r, hv, fun i => projected_bounds hv hβ hg (hD i) (hr (.inl (.inl i))),
    fun i => projected_bounds hv hβ hg (hD' i) (hr (.inl (.inr i))),
    fun i j => edge _ _ _ hβ (hr (.inr (.inl (i,j)))) (hr (.inr (.inr (i,j))))⟩

/-- A concrete choice of distinct positive interpolation nodes. -/
theorem positive_nodes (q : ℕ) :
    Function.Injective (fun i : Fin q => (i.val : ℝ) + 1) ∧
      ∀ i : Fin q, 0 < (i.val : ℝ) + 1 := by
  refine ⟨fun i j h => Fin.ext (Nat.cast_injective (add_right_cancel h)), fun i => ?_⟩
  positivity

end Calibration.Directions
