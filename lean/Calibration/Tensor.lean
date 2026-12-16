import Calibration.Recurrence
import Mathlib.Data.Sym.Card
import Calibration.Matching
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
open Finset
/-!
# The alternative tensor direction bank

The positive-node evaluation map has a bounded real left inverse. The proof
uses the weighted Rolle argument from Matching. The positive projection is
constructed deterministically as I + t vvᵀ for an integer 0 ≤ t ≤ m², where
v is an analytical witness from the direct bank. Measuring v is unnecessary.
-/
noncomputable section
namespace Calibration.Tensor
open Directions Matching
open scoped RealInnerProductSpace

variable {m n q d : ℕ}

/-- Standard positional notation, least significant digit first. -/
def encode (B : ℕ) (digits : Fin n → ℕ) := ∑ j, B ^ j.val * digits j

theorem encode_succ (B : ℕ) (digits : Fin (n+1) → ℕ) :
    encode B digits = digits 0 + B * encode B (fun j : Fin n => digits j.succ) := by
  unfold encode
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]

theorem encode_unique {B : ℕ} (hB : 0 < B) {a b : Fin n → ℕ}
    (ha : ∀ j, a j < B) (hb : ∀ j, b j < B) (h : encode B a = encode B b) : a = b := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [encode_succ, encode_succ] at h
    have h0 := congrArg (fun t => t % B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at h0
    rw [h0] at h
    have ht := ih (a := fun i => a i.succ) (b := fun i => b i.succ)
      (fun _ => ha _) (fun _ => hb _) (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h))
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

def exponent (B : ℕ) (a : Fin (n+1) → ℕ) :=
  encode B (fun j : Fin n => a j.succ)

/-- Fixed homogeneity determines the first coordinate, omitted in the encoding. -/
theorem exponent_unique {ν R : ℕ} (hν : ν ≤ R) {a b : Fin (n+1) → ℕ}
    (ha : ∑ j, a j = ν) (hb : ∑ j, b j = ν)
    (he : exponent (R+1) a = exponent (R+1) b) : a = b := by
  have hdigit (c : Fin (n+1) → ℕ) (hc : ∑ j, c j = ν) (j : Fin n) :
      c j.succ < R+1 :=
    Nat.lt_succ_of_le ((single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ j.succ)).trans
      (hc.le.trans hν))
  have ht := encode_unique (Nat.succ_pos R) (hdigit a ha) (hdigit b hb) he
  rw [Fin.sum_univ_succ, ht] at ha
  rw [Fin.sum_univ_succ] at hb
  funext i
  exact Fin.cases (Nat.add_right_cancel (ha.trans hb.symm)) (fun j => congrFun ht j) i

def monomialRow (n B : ℕ) (t : ℝ) : Fin (n+1) → ℝ :=
  Fin.cons 1 (fun j : Fin n => t ^ (B ^ j.val))

theorem monomial_identity (B : ℕ) (t : ℝ) (a : Fin (n+1) → ℕ) :
    ∏ j, monomialRow n B t j ^ a j = t ^ exponent B a := by
  rw [Fin.prod_univ_succ]
  simp only [monomialRow, Fin.cons_zero, Fin.cons_succ, one_pow, one_mul, ← pow_mul,
    exponent, encode, Finset.prod_pow_eq_pow_sum]

/-- Evaluation after any nonzero row scaling. -/
def evaluate (e : Fin d → ℕ) (z w : Fin q → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
  { toFun := fun c i => w i * ∑ j, c j * z i ^ e j
    map_add' := by
      intro c c'
      ext i
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    map_smul' := by
      intro r c
      ext i
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring }

theorem square_kernel (e : Fin d → ℕ) (z : Fin d → ℝ)
    (he : Function.Injective e) (hz : Function.Injective z) (hp : ∀ i, 0 < z i)
    (c : Fin d → ℝ) (hzero : ∀ i, ∑ j, c j * z i ^ e j = 0) : c = 0 := by
  ext i
  let k : Fin d → ℕ := fun j => e j + 1
  let a := fun j => c j / (k j : ℝ)
  have hk : ∀ j, 0 < k j := fun _ => Nat.succ_pos _
  have hg : ∀ l, gradTest k a (z l) = 0 := by
    intro l
    unfold gradTest
    refine Eq.trans (Finset.sum_congr rfl ?_) (hzero l)
    intro j _
    have hj : (k j : ℝ) ≠ 0 := by exact_mod_cast (hk j).ne'
    rw [← mul_assoc, show a j = c j / (k j : ℝ) by rfl, div_mul_cancel₀ _ hj]
    simp [k]
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image univ z ⟨i, mem_univ _⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image univ z ⟨i, mem_univ _⟩
  have h := product_bound (hi := z r) (hp l) k hk (fun _ _ h => he (Nat.succ.inj h)) z a i
    (fun j => ⟨hl j (mem_univ _), hr j (mem_univ _)⟩) hz (fun j _ => hg j)
  rw [hg i, abs_zero, mul_zero] at h
  have hpr : 0 < |∏ j ∈ exceptIdx i, (z i - z j)| :=
    abs_pos.mpr (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hz.ne (Ne.symm (mem_exceptIdx.mp hj))))
  have hsum : (∑ j, |a j|) ≤ 0 :=
    le_of_mul_le_mul_right (by rw [zero_mul]; exact h) hpr
  have hai : |a i| ≤ 0 :=
    (single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hsum
  exact (div_eq_zero_iff.mp (abs_nonpos_iff.mp hai)).resolve_right
    (by exact_mod_cast (hk i).ne')

theorem full_rank (e : Fin d → ℕ) (z w : Fin q → ℝ)
    (hd : d ≤ q) (he : Function.Injective e) (hz : Function.Injective z)
    (hp : ∀ i, 0 < z i) (hw : ∀ i, w i ≠ 0) :
    Function.Injective (evaluate e z w) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  intro c hc
  refine square_kernel e (z ∘ Fin.castLE hd) he (hz.comp (Fin.castLE_injective hd))
    (fun j => hp _) c ?_
  intro i
  exact (mul_eq_zero.mp (congrFun hc (Fin.castLE hd i))).resolve_left (hw _)

theorem left_inverse (e : Fin d → ℕ) (z w : Fin q → ℝ)
    (hd : d ≤ q) (he : Function.Injective e) (hz : Function.Injective z)
    (hp : ∀ i, 0 < z i) (hw : ∀ i, w i ≠ 0) :
    ∃ L : (Fin q → ℝ) →L[ℝ] (Fin d → ℝ),
      (∀ c, L (evaluate e z w c) = c) ∧
      (∀ c c', ‖c - c'‖ ≤ ‖L‖ * ‖evaluate e z w c - evaluate e z w c'‖) := by
  obtain ⟨A, hA⟩ := (evaluate e z w).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (full_rank e z w hd he hz hp hw))
  let L := A.toContinuousLinearMap
  have hinv : ∀ c, L (evaluate e z w c) = c :=
    fun c => DFunLike.congr_fun hA c
  refine ⟨L, hinv, fun c c' => ?_⟩
  simpa only [map_sub, hinv] using L.le_opNorm (evaluate e z w c - evaluate e z w c')

/-- Multivariate monomials, with any positive normalizer per direction.
Take N i to be the Euclidean norm of the raw row at z i. -/
def homogeneous (R : ℕ) (a : Fin d → Fin (n+1) → ℕ) (z N : Fin q → ℝ)
    (c : Fin d → ℝ) (i : Fin q) :=
  ∑ j, c j * ∏ l, (monomialRow n (R+1) (z i) l / N i) ^ a j l

theorem homogeneous_inverse {ν R : ℕ} (hν : ν ≤ R) (hd : d ≤ q)
    (a : Fin d → Fin (n+1) → ℕ) (ha : Function.Injective a)
    (hdeg : ∀ j, ∑ l, a j l = ν)
    (z N : Fin q → ℝ) (hz : Function.Injective z) (hp : ∀ i, 0 < z i)
    (hN : ∀ i, 0 < N i) :
    ∃ L : (Fin q → ℝ) →L[ℝ] (Fin d → ℝ),
      (∀ c, L (homogeneous R a z N c) = c) ∧
      (∀ c c', ‖c - c'‖ ≤ ‖L‖ * ‖homogeneous R a z N c - homogeneous R a z N c'‖) := by
  let e := fun j => exponent (R+1) (a j)
  let w := fun i => ((N i) ^ ν)⁻¹
  have he : Function.Injective e :=
    fun j l h => ha (exponent_unique hν (hdeg j) (hdeg l) h)
  have hh : ∀ c, homogeneous R a z N c = evaluate e z w c := by
    intro c
    ext i
    change (∑ j, c j * ∏ l, (monomialRow n (R+1) (z i) l / N i) ^ a j l) =
      w i * ∑ j, c j * z i ^ e j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [div_pow, Finset.prod_div_distrib, monomial_identity,
      Finset.prod_pow_eq_pow_sum, hdeg, e, w]
    ring
  simp only [hh]
  exact left_inverse e z w hd he hz hp (fun i => inv_ne_zero (pow_ne_zero ν (hN i).ne'))

/-- Every square row submatrix at distinct positive nodes is injective. -/
theorem full_spark (e : Fin d → ℕ) (z w : Fin q → ℝ)
    (he : Function.Injective e) (hz : Function.Injective z)
    (hp : ∀ i, 0 < z i) (hw : ∀ i, w i ≠ 0)
    (rows : Fin d ↪ Fin q) :
    Function.Injective (evaluate e (z ∘ rows) (w ∘ rows)) :=
  full_rank e _ _ le_rfl he (hz.comp rows.injective) (fun _ => hp _) (fun _ => hw _)

section Projection

/-- Two distinct integers are at least one unit apart. -/
theorem integer_gap {a b : ℕ} (h : a ≠ b) : 1 ≤ |(a : ℝ) - b| := by
  rcases lt_or_gt_of_ne h with hab | hab
  · apply le_trans _ (neg_le_abs _)
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  · apply le_trans _ (le_abs_self _)
    have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab
    linarith

theorem at_most_one (u v : ℝ) (M : ℕ) :
    ((Finset.range (M+1)).filter (fun t : ℕ => |u + t * v| < |v| / 2)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  by_contra hne
  have h : |v| ≤ |u + a * v| + |u + b * v| := by
    calc
      _ ≤ |(a : ℝ) - b| * |v| := le_mul_of_one_le_left (abs_nonneg _) (integer_gap hne)
      _ = |(u + a * v) - (u + b * v)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ _ := abs_sub _ _
  linarith

/-- One integer works simultaneously for all affine forms. -/
theorem finite_avoidance {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ∃ t : ℕ, t ≤ Fintype.card ι ∧ ∀ j, |v j| / 2 ≤ |u j + t * v j| := by
  classical
  let M := Fintype.card ι
  let bad := fun j => (Finset.range (M+1)).filter (fun t : ℕ => |u j + t * v j| < |v j| / 2)
  have h : (univ.biUnion bad).card < (Finset.range (M+1)).card := by
    rw [Finset.card_range]
    calc
      _ ≤ ∑ j, (bad j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : ι, 1 := Finset.sum_le_sum (fun j _ => at_most_one _ _ _)
      _ = M := by simp [M]
      _ < _ := Nat.lt_succ_self _
  obtain ⟨t, ht, hgood⟩ := Finset.exists_mem_not_mem_of_card_lt_card h
  refine ⟨t, Nat.le_of_lt_succ (Finset.mem_range.mp ht), fun j => ?_⟩
  apply le_of_not_gt
  intro hlt
  exact hgood (Finset.mem_biUnion.mpr ⟨j, mem_univ _, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩)

/-- Flattened identity matrix and the positive perturbation I + t vvᵀ. -/
def identity (n : ℕ) : Factors n :=
  (WithLp.equiv 2 _).symm fun ij => if ij.1 = ij.2 then 1 else 0

def witness (t : ℕ) (v : Vec n) : Factors n := identity n + (t : ℝ) • factor v

theorem identity_inner (x : Vec n) : ⟪identity n, factor x⟫ = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq x, inner_eq_sum, inner_eq_sum, Fintype.sum_prod_type]
  simp [identity, factor]

theorem witness_inner (t : ℕ) (v x : Vec n) :
    ⟪witness t v, factor x⟫ = ‖x‖^2 + (t : ℝ) * ⟪v,x⟫ ^ 2 := by
  rw [witness, inner_add_left, identity_inner, real_inner_smul_left, factor_inner]

theorem witness_nonnegative (t : ℕ) (v x : Vec n) :
    ‖x‖ ^ 2 ≤ ⟪witness t v, factor x⟫ := by
  rw [witness_inner]
  exact le_add_of_nonneg_right (by positivity)

theorem witness_bounded (t : ℕ) (ht : t ≤ m^2) (v : Vec n) (hv : ‖v‖ = 1) :
    ‖witness t v‖ ≤ ‖identity n‖ + (m : ℝ)^2 := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), factor_norm, hv,
    one_pow, mul_one]
  exact_mod_cast ht

theorem witness_symmetric (t : ℕ) (v : Vec n) (i j : Fin n) :
    witness t v (i,j) = witness t v (j,i) := by
  simp only [witness, identity, factor, PiLp.add_apply, PiLp.smul_apply]
  change (if i = j then (1 : ℝ) else 0) + t * (v i * v j) =
    (if j = i then 1 else 0) + t * (v j * v i)
  by_cases h : i = j
  · subst j; rfl
  · rw [if_neg h, if_neg (Ne.symm h), mul_comm (v i)]

theorem witness_gains {g G : ℝ} (hg : 0 < g) (t : ℕ) (ht : t ≤ m^2) (v : Vec n)
    (hv : ‖v‖ = 1) (x : Vec n) (hx : ‖x‖ ∈ Set.Icc g G) :
    ⟪witness t v, factor x⟫ ∈ Set.Icc (g^2) ((1 + (m : ℝ)^2)*G^2) := by
  refine ⟨(pow_le_pow_left₀ hg.le hx.1 2).trans (witness_nonnegative t v x), ?_⟩
  have h := abs_real_inner_le_norm v x
  rw [hv, one_mul] at h
  rw [witness_inner, add_mul, one_mul]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx.2 _) ?_
  have hp : ⟪v,x⟫ ^ 2 ≤ G ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.trans hx.2) _
  exact mul_le_mul (by exact_mod_cast ht) hp (sq_nonneg _) (by positivity)

/-- A positive, symmetric analytical witness with a uniform norm bound. The
constants precede the compared dictionaries. They are independent of the
choice of test direction and of the integer perturbation used in the proof. -/
theorem positive_projection (hn : 0 < n) (hm : 0 < m) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (g G : ℝ), 0 < g → ∀ (D D' : Fin m → Vec n),
      (∀ i, ‖D i‖ ∈ Set.Icc g G) → (∀ i, ‖D' i‖ ∈ Set.Icc g G) →
      ∃ U : Factors n,
        (∀ i j : Fin n, U (i,j) = U (j,i)) ∧
        (∀ x : Vec n, ‖x‖^2 ≤ ⟪U,factor x⟫) ∧
        ‖U‖ ≤ ‖identity n‖ + (m : ℝ)^2 ∧
        (∀ i, ⟪U,factor (D i)⟫ ∈ Set.Icc (g^2) ((1+(m:ℝ)^2)*G^2)) ∧
        (∀ i, ⟪U,factor (D' i)⟫ ∈ Set.Icc (g^2) ((1+(m:ℝ)^2)*G^2)) ∧
        ∀ i j, κ * dist (factor (D i)) (factor (D' j)) ≤
          |⟪U,factor (D i)⟫ - ⟪U,factor (D' j)⟫| := by
  obtain ⟨β, hβ, h⟩ := direct_bank hn hm (positive_nodes (directCount m n)).1
  refine ⟨β^2/2, by positivity, fun g G hg D D' hD hD' => ?_⟩
  obtain ⟨r, hv, _, _, hedge⟩ := h g G hg D D' hD hD'
  let v := unitRow n ((r.val : ℝ) + 1)
  let u := fun ij : Fin m × Fin m => ‖D ij.1‖^2 - ‖D' ij.2‖^2
  let f := fun ij : Fin m × Fin m => ⟪v,D ij.1⟫^2 - ⟪v,D' ij.2⟫^2
  obtain ⟨t, ht, ht'⟩ := finite_avoidance u f
  have htM : t ≤ m^2 := by simpa [pow_two] using ht
  refine ⟨witness t v, witness_symmetric t v, witness_nonnegative t v,
    witness_bounded t htM v hv,
    fun i => witness_gains hg t htM v hv _ (hD i),
    fun i => witness_gains hg t htM v hv _ (hD' i), ?_⟩
  intro i j
  calc
    _ = β^2 * dist (factor (D i)) (factor (D' j)) / 2 := by ring
    _ ≤ |f (i,j)| / 2 := div_le_div_of_nonneg_right (hedge i j) (by norm_num)
    _ ≤ |u (i,j) + t * f (i,j)| := ht' (i,j)
    _ = _ := by rw [witness_inner, witness_inner]; unfold u f; congr 1; ring

end Projection


section Contraction

/-- Flattened k-fold tensor, with the Frobenius norm on the entries. -/
abbrev TensorSpace (n k : ℕ) :=
  EuclideanSpace ℝ (Fin k → (Fin n × Fin n))

def tensorPower (k : ℕ) (U : Factors n) : TensorSpace n k :=
  (WithLp.equiv 2 _).symm (fun r => ∏ j, U (r j))

theorem tensor_inner (k : ℕ) (U X : Factors n) :
    ⟪tensorPower k U, tensorPower k X⟫ = ⟪U,X⟫ ^ k := by
  rw [inner_eq_sum, inner_eq_sum]
  have h := Fintype.prod_sum (fun _ : Fin k => fun j : Fin n × Fin n => U j * X j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_mul_distrib] at h
  exact h.symm

theorem tensor_norm (k : ℕ) (U : Factors n) :
    ‖tensorPower k U‖ = ‖U‖ ^ k := by
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).mp
  rw [← real_inner_self_eq_norm_sq, tensor_inner, real_inner_self_eq_norm_sq, ← pow_mul,
    Nat.mul_comm, pow_mul]

def tensorSum (k : ℕ) (X : Fin m → Factors n) : TensorSpace n k := ∑ j, tensorPower k (X j)

theorem contraction (U : Factors n) (X Y : Fin m → Factors n) (k : ℕ) :
    |(∑ j, ⟪U,X j⟫ ^ k) - (∑ j, ⟪U,Y j⟫ ^ k)| ≤
      ‖U‖ ^ k * ‖tensorSum k X - tensorSum k Y‖ := by
  have h := abs_real_inner_le_norm (tensorPower k U) (tensorSum k X - tensorSum k Y)
  rw [inner_sub_right, tensor_norm] at h
  simpa only [tensorSum, inner_sum, tensor_inner] using h

/-- Equation eq:tensorbound implies both inverse branches, uniformly in the
orders selected for each pair. The witness U is internal to the proof. -/
theorem inverse_from_tensors {Θ F Y : Type*} [MetricSpace F] [MetricSpace Y]
    {g G E L : ℝ} (hm : 0 < m) (hn : 0 < n) (hg : 0 < g) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (D : Θ → Fin m → Vec n) (b : Θ → F) (T : Θ → Y) (gap : Θ → ℝ)
    (hD : ∀ θ j, ‖D θ j‖ ∈ Set.Icc g G)
    (hlift : ∀ θ u (π : Equiv.Perm (Fin m)) (R : ℝ),
      (∀ j, dist (factor (D θ j)) (factor (D u (π j))) ≤ R) → dist (T θ) (T u) ≤ L * R)
    (hgap : ∀ θ i j, i ≠ j → gap θ ≤ dist (factor (D θ i)) (factor (D θ j)))
    (htensor : ∀ θ u, ∃ k : Fin m → ℕ, (∀ j, 0 < k j) ∧
      (∀ j, k j ≤ 2*m+1) ∧ Function.Injective k ∧
      ∀ j, ‖tensorSum (k j) (factor ∘ D θ) - tensorSum (k j) (factor ∘ D u)‖ ≤
        E * dist (b θ) (b u)) :
    ∃ C : ℝ, 0 ≤ C ∧ Upper.Inverse b T gap m C := by
  obtain ⟨κ, hκ, hproj⟩ := positive_projection hn hm
  let M := 1 + (‖identity n‖ + (m : ℝ)^2)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  refine inverse_from_projections (lo := g^2) (hi := (1+(m:ℝ)^2)*G^2) hm
    (by positivity) hκ (E := M^(2*m+1)*E) (by positivity) hL
    (fun θ i => factor (D θ i)) b T gap hlift hgap ?_
  intro θ u
  obtain ⟨U, _, _, hU, ha, hb, hcross⟩ := hproj g G hg (D θ) (D u) (hD θ) (hD u)
  obtain ⟨k, hk, hk', hinj, ht⟩ := htensor θ u
  refine ⟨(fun i => ⟪U,factor (D θ i)⟫), (fun i => ⟪U,factor (D u i)⟫),
    k, hk, hk', hinj, ha, hb, hcross, ?_⟩
  intro j
  have hp : ‖U‖ ^ k j ≤ M ^ (2*m+1) :=
    (pow_le_pow_left₀ (norm_nonneg _) (hU.trans (le_add_of_nonneg_left zero_le_one)) _).trans
      (pow_le_pow_right₀ hM (hk' j))
  rw [mul_assoc]
  exact (contraction U (factor ∘ D θ) (factor ∘ D u) (k j)).trans
    (mul_le_mul hp (ht j) (norm_nonneg _) (pow_nonneg hM0.le _))

end Contraction

section Count

def tensorCount (m n : ℕ) := Nat.choose (n+(4*m+2)-1) (4*m+2)

theorem count_two (m : ℕ) : tensorCount m 2 = 4*m+3 := by
  unfold tensorCount
  rw [show 2 + (4*m+2) -1 = 4*m+2+1 by omega, Nat.choose_succ_self_right]

theorem smaller_two (hm : 2 ≤ m) : tensorCount m 2 < directCount m 2 := by
  rw [count_two, directCount]
  norm_num
  nlinarith

theorem count_step (hn : 2 ≤ n) :
    tensorCount m n + 2*m*(m+1) ≤ tensorCount m (n+1) := by
  let R := 4*m+2
  have hR : 0 < R := by unfold R; omega
  change Nat.choose (n+R-1) R + _ ≤ Nat.choose (n+1+R-1) R
  rw [show n+1+R-1 = (n+R-1)+1 by omega, Nat.choose_succ_left _ _ hR]
  have hchoose := Nat.choose_le_choose (R-1) (show R+1 ≤ n+R-1 by omega)
  rw [Nat.choose_symm_of_eq_add (show R+1 = (R-1) + 2 by omega),
    Nat.choose_two_right] at hchoose
  have hbound : 2*m*(m+1) ≤ (R+1)*(R+1-1)/2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2), Nat.add_sub_cancel]
    unfold R
    nlinarith
  omega

theorem smaller_high (hn : 3 ≤ n) : directCount m n < tensorCount m n := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold tensorCount directCount
    rw [Nat.choose_symm_of_eq_add (show 3+(4*m+2)-1 = 4*m+2+2 by omega),
      Nat.choose_two_right]
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    norm_num
    nlinarith
  | succ n hn ih =>
    have h := count_step (m := m) (show 2 ≤ n by omega)
    have he : directCount m (n+1) = directCount m n + 2*m*(m+1) := by
      unfold directCount
      rw [show n+1-1 = n-1+1 by omega, Nat.mul_add]
      ring
    rw [he]
    exact lt_of_lt_of_le (Nat.add_lt_add_right ih _) h

theorem plenty (hn : 2 ≤ n) : 2*m*(n-1) < tensorCount m n := by
  by_cases h : n = 2
  · subst n; rw [count_two]; omega
  have ht : 2*m ≤ 2*m*(m+1) := by nlinarith
  exact lt_trans (Nat.lt_succ_of_le (Nat.mul_le_mul_right (n-1) ht))
    (smaller_high (by omega : 3 ≤ n))

end Count


section Monomials

def counts (a : Fin n → ℕ) := ∑ i, Multiset.replicate (a i) i

theorem counts_card (a : Fin n → ℕ) : (counts a).card = ∑ i, a i := by
  simp [counts, Multiset.card_sum]

theorem counts_count (a : Fin n → ℕ) (i : Fin n) : (counts a).count i = a i := by
  simp [counts, Multiset.count_sum', Multiset.count_replicate]

/-- Coordinate counts give a bijection between degree-ν homogeneous
monomials and multisets of ν coordinate indices. -/
def monomialEquiv (n ν : ℕ) :
    {a : Fin n → ℕ // ∑ i, a i = ν} ≃ Sym (Fin n) ν where
  toFun a := ⟨counts a.val, (counts_card _).trans a.property⟩
  invFun s := ⟨fun i => s.val.count i, by
    rw [Multiset.sum_count_eq_card (fun i _ => Finset.mem_univ i)]
    exact s.property⟩
  left_inv a := Subtype.ext (funext (counts_count a.val))
  right_inv s := Subtype.ext (Multiset.ext' (by
    intro i
    exact counts_count (fun j => s.val.count j) i))

theorem monomial_count (n ν : ℕ) :
    Nat.card {a : Fin n → ℕ // ∑ i, a i = ν} = (n+ν-1).choose ν := by
  rw [Nat.card_congr (monomialEquiv n ν), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]

theorem enough_rows {ν R : ℕ} (hν : ν ≤ R)
    (a : Fin d → Fin (n+1) → ℕ) (ha : Function.Injective a)
    (hdeg : ∀ j, ∑ l, a j l = ν) :
    d ≤ Nat.choose (n+1+R-1) R := by
  let f : Fin d → Sym (Fin (n+1)) ν := fun i : Fin d => (⟨counts (a i), (counts_card _).trans (hdeg i)⟩ :
    Sym (Fin (n+1)) ν)
  have hf : Function.Injective f := by
    intro i j h
    apply ha
    funext l
    have h' : counts (a i) = counts (a j) := congrArg Subtype.val h
    rw [← counts_count (a i) l, ← counts_count (a j) l, h']
  have h := Fintype.card_le_of_injective f hf
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fin] at h
  rw [Nat.choose_symm_of_eq_add (show n+1+R-1 = R+n by omega)]
  rw [Nat.choose_symm_of_eq_add (show n+1+ν-1 = ν+n by omega)] at h
  exact h.trans (Nat.choose_le_choose n (by omega))

def tensorRow (n m : ℕ) (t : ℝ) : Vec (n+1) :=
  (WithLp.equiv 2 _).symm (monomialRow n (4*m+3) t)

def tensorUnit (n m : ℕ) (t : ℝ) : Vec (n+1) :=
  ‖tensorRow n m t‖⁻¹ • tensorRow n m t

theorem tensorRow_ne (n m : ℕ) (t : ℝ) : tensorRow n m t ≠ 0 := by
  intro he
  have h := congrArg (fun x : Vec (n+1) => x 0) he
  change monomialRow n (4*m+3) t 0 = (0 : ℝ) at h
  simp [monomialRow] at h

theorem tensorUnit_norm (n m : ℕ) (t : ℝ) : ‖tensorUnit n m t‖ = 1 := by
  rw [tensorUnit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (tensorRow_ne n m t))]

theorem tensorUnit_apply (n m : ℕ) (t : ℝ) (i : Fin (n+1)) :
    tensorUnit n m t i = monomialRow n (4*m+3) t i / ‖tensorRow n m t‖ := by
  rw [div_eq_inv_mul, tensorUnit, PiLp.smul_apply]
  rfl

/-- The claimed row count suffices for every homogeneous degree, including
after normalization of every row to Euclidean length one. -/
theorem tensor_left_inverse {ν : ℕ} (hν : ν ≤ 4*m+2)
    (a : Fin d → Fin (n+1) → ℕ) (ha : Function.Injective a)
    (hdeg : ∀ j, ∑ l, a j l = ν) (t : Fin (tensorCount m (n+1)) → ℝ)
    (ht : Function.Injective t) (hp : ∀ i, 0 < t i) :
    let E := fun (c : Fin d → ℝ) i =>
      ∑ j, c j * ∏ l, (tensorUnit n m (t i) l) ^ a j l
    ∃ L : (Fin (tensorCount m (n+1)) → ℝ) →L[ℝ] (Fin d → ℝ),
      (∀ c, L (E c) = c) ∧ (∀ c c', ‖c - c'‖ ≤ ‖L‖ * ‖E c - E c'‖) := by
  simp only [tensorUnit_apply]
  exact homogeneous_inverse hν (enough_rows hν a ha hdeg) a ha hdeg t
    (fun i => ‖tensorRow n m (t i)‖) ht hp (fun _ => norm_pos_iff.mpr (tensorRow_ne _ _ _))

end Monomials

section Avoidance

/-- Degree-one exponent list for the tensor bank. -/
def rowPowers (n m : ℕ) : Fin (n+1) → ℕ :=
  Fin.cons 0 (fun j : Fin n => (4*m+3)^j.val)

theorem rowPowers_inj (n m : ℕ) : Function.Injective (rowPowers n m) := by
  intro i j
  refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;>
    simp only [rowPowers, Fin.cons_zero, Fin.cons_succ]
  · intro _; trivial
  · intro h; exact (ne_of_lt (show 0 < (4*m+3)^l.val by positivity) h).elim
  · intro h; exact (ne_of_gt (show 0 < (4*m+3)^r.val by positivity) h).elim
  · intro h
    exact congrArg Fin.succ (Fin.ext ((pow_right_strictMono₀ (show 1 < 4*m+3 by omega)).injective h))

theorem rowPower_eval (n m : ℕ) (t : ℝ) (i : Fin (n+1)) :
    tensorRow n m t i = t ^ rowPowers n m i := by
  change monomialRow n (4*m+3) t i = t ^ rowPowers n m i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [monomialRow, rowPowers]

theorem tensor_zero_count {t : Fin q → ℝ} (ht : Function.Injective t)
    (hp : ∀ i, 0 < t i) (m : ℕ) {x : Vec (n+1)} (hx : x ≠ 0) :
    #{i | ⟪tensorUnit n m (t i), x⟫ = 0} ≤ n := by
  classical
  by_contra! h
  obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq (show n+1 ≤
      #{i | ⟪tensorUnit n m (t i), x⟫ = 0} from h)
  let e := (equivFinOfCardEq hcard).symm
  let z : Fin (n+1) → ℝ := fun j => t (e j).val
  have hf : Function.Injective z := ht.comp (Subtype.val_injective.comp e.injective)
  apply hx
  have hh : (fun i : Fin (n+1) => x i) = 0 := by
    refine square_kernel (rowPowers n m) z (rowPowers_inj _ _) hf (fun _ => hp _) _ ?_
    intro j
    have hzero := (mem_filter.mp (hsub (e j).property)).2
    rw [tensorUnit, real_inner_smul_left, mul_eq_zero] at hzero
    have h' := hzero.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (tensorRow_ne _ _ _)))
    rw [inner_eq_sum] at h'
    refine Eq.trans (Finset.sum_congr rfl ?_) h'
    intro l _
    rw [rowPower_eval, mul_comm]
  exact PiLp.ext fun i => congrFun hh i

theorem tensor_avoids {t : Fin q → ℝ} (ht : Function.Injective t) (hp : ∀ i, 0 < t i) (m : ℕ)
    {ι : Type*} [Fintype ι] (hcount : Fintype.card ι * n < q)
    (Z : ι → Vec (n+1)) (hz : ∀ j, Z j ≠ 0) :
    ∃ i, ∀ j, ⟪tensorUnit n m (t i), Z j⟫ ≠ 0 := by
  classical
  let bad : ι → Finset (Fin q) := fun j => {i | ⟪tensorUnit n m (t i), Z j⟫ = 0}
  have hcard : #(univ.biUnion bad) < #(univ : Finset (Fin q)) := by
    calc
      _ ≤ ∑ j, #(bad j) := card_biUnion_le
      _ ≤ ∑ _j : ι, n := sum_le_sum fun j _ => tensor_zero_count ht hp m (hz j)
      _ < _ := by simpa using hcount
  obtain ⟨i, _, hi⟩ := exists_mem_not_mem_of_card_lt_card hcard
  exact ⟨i, fun j hj => hi (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)⟩

/-- The lower constant is independent of the collection of test vectors.
Allowing zero vectors here handles all coincidences and sign flips. -/
theorem tensor_uniform {t : Fin q → ℝ} (ht : Function.Injective t) (hp : ∀ i, 0 < t i) (m : ℕ)
    (ι : Type*) [Fintype ι] [Nonempty ι] (hcount : Fintype.card ι * n < q) :
    ∃ β : ℝ, 0 < β ∧ ∀ Z : ι → Vec (n+1), ∃ i, ∀ j, β * ‖Z j‖ ≤ |⟪tensorUnit n m (t i), Z j⟫| := by
  classical
  let S := Metric.sphere (0 : Vec (n+1)) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let u : S := ⟨tensorUnit n m 1, by rw [Metric.mem_sphere, dist_zero_right, tensorUnit_norm n m]⟩
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let val := fun (i : Fin q) (j : ι) (Z : ι → S) => |⟪tensorUnit n m (t i), (Z j).val⟫|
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
      have h : (Y j).val ∈ Metric.sphere (0 : Vec (n+1)) 1 := (Y j).property
      rw [Metric.mem_sphere, dist_zero_right] at h
      exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
    obtain ⟨i, hi⟩ := tensor_avoids ht hp m hcount (fun j => (Y j).val) hy'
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
    have hj : best Y ≤ |⟪tensorUnit n m (t i), (normalize j).val⟫| :=
      hbest.trans (inf'_le (fun j => val i j normalize) (mem_univ j))
    by_cases h : Z j = 0
    · simp [h]
    · simp only [normalize, dif_neg h, real_inner_smul_right, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hj
      rw [mul_comm]
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hj


/-- Along one measured direction, all factors from both lists are
bounded below by a constant independent of their mutual separations. -/
theorem informative_row (hm : 0 < m) (hn : 1 ≤ n)
    (t : Fin (tensorCount m (n+1)) → ℝ)
    (ht : Function.Injective t) (hp : ∀ i, 0 < t i) :
    ∃ β : ℝ, 0 < β ∧ ∀ (g G : ℝ), 0 < g → ∀ D D' : Fin m → Vec (n+1),
      (∀ i, ‖D i‖ ∈ Set.Icc g G) → (∀ i, ‖D' i‖ ∈ Set.Icc g G) →
      ∃ r : Fin (tensorCount m (n+1)),
        let v := tensorUnit n m (t r)
        ‖v‖ = 1 ∧
        (∀ i, ⟪v,D i⟫^2 ∈ Set.Icc (β^2*g^2) (G^2)) ∧
        (∀ i, ⟪v,D' i⟫^2 ∈ Set.Icc (β^2*g^2) (G^2)) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcard : Fintype.card (Fin m ⊕ Fin m) * n < tensorCount m (n+1) := by
    simpa [two_mul] using (plenty (m := m) (show 2 ≤ n+1 by omega))
  obtain ⟨β, hβ, h⟩ := tensor_uniform ht hp m (Fin m ⊕ Fin m) hcard
  refine ⟨β, hβ, fun g G hg D D' hD hD' => ?_⟩
  obtain ⟨r, hr⟩ := h (Sum.elim D D')
  have hv := tensorUnit_norm n m (t r)
  exact ⟨r, hv, fun i => projected_bounds hv hβ hg (hD i) (hr (.inl i)),
    fun i => projected_bounds hv hβ hg (hD' i) (hr (.inr i))⟩

end Avoidance

section Recovery

variable {k : ℕ}
abbrev Slots (n k : ℕ) := Fin k → Fin n × Fin n

def orders (f : Slots n k) (l : Fin n) :=
  #{j | (f j).1 = l} + #{j | (f j).2 = l}

theorem orders_degree (f : Slots n k) : ∑ j, orders f j = 2*k := by
  unfold orders
  rw [sum_add_distrib]
  have aux (g : Fin k → Fin n) : ∑ i, #{j | g j = i} = k := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  exact (congrArg₂ (· + ·) (aux (fun i => (f i).1)) (aux (fun i => (f i).2))).trans
    (two_mul _).symm

theorem tensor_monomial (x : Vec n) (f : Slots n k) :
    tensorPower k (factor x) f = ∏ j, x j ^ orders f j := by
  change ∏ j, x (f j).1 * x (f j).2 = _
  simp only [orders, pow_add, prod_mul_distrib]
  have aux (g : Fin k → Fin n) : ∏ j, x (g j) = ∏ i, x i ^ #{j | g j = i} := by
    simpa only [prod_const] using (Finset.prod_fiberwise' univ g (fun i => x i)).symm
  exact congrArg₂ (· * ·) (aux (fun i => (f i).1)) (aux (fun i => (f i).2))

def allOrders (n k : ℕ) := (Finset.univ : Finset (Slots n k)).image orders

def orderIndex (n k : ℕ) : Fin (allOrders n k).card ≃ (allOrders n k) :=
  (Finset.equivFinOfCardEq rfl).symm

def coord (n k : ℕ) (i : Fin (allOrders n k).card) : Fin n → ℕ := (orderIndex n k i).val

def coefficient (T : TensorSpace n k) (i : Fin (allOrders n k).card) : ℝ :=
  ∑ f : Slots n k, if orders f = coord n k i then T f else 0

theorem polynomial_decomposition (v : Vec n) (T : TensorSpace n k) :
    ∑ j, coefficient T j * ∏ l, (v l) ^ coord n k j l =
      ⟪tensorPower k (factor v),T⟫ := by
  rw [inner_eq_sum]
  let F : (Fin n → ℕ) → ℝ := fun a =>
    ∑ f : Slots n k with orders f = a, tensorPower k (factor v) f * T f
  have hsum : ∑ i : (allOrders n k), F i.val =
      ∑ f, tensorPower k (factor v) f * T f := by
    rw [Finset.sum_coe_sort]
    exact Finset.sum_fiberwise_of_maps_to (g := orders)
      (fun f hf => Finset.mem_image_of_mem _ hf) _
  refine Eq.trans ?_ hsum
  refine Fintype.sum_equiv (orderIndex n k) _ _ ?_
  intro i
  unfold coefficient F
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [tensor_monomial, (Finset.mem_filter.mp hf).2, mul_comm]
  rfl

def SymmetricEntries (T : TensorSpace n k) : Prop :=
  ∀ f g : Slots n k, orders f = orders g → T f = T g

theorem symmetric_sum (D : Fin m → Vec n) (k : ℕ) :
    SymmetricEntries (tensorSum k (factor ∘ D)) := by
  unfold tensorSum
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; intro f g _; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    intro f g h
    rw [PiLp.add_apply, PiLp.add_apply, ih f g h]
    simp only [Function.comp_apply, tensor_monomial, h]

theorem entry_le (T : TensorSpace n k) (hs : SymmetricEntries T) (f : Slots n k) :
    ‖T f‖ ≤ ‖coefficient T‖ := by
  have h := (orderIndex n k).surjective
    ⟨orders f, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨i, hi⟩ := h
  have hi' : coord n k i = orders f := congrArg Subtype.val hi
  refine le_trans ?_ (norm_le_pi_norm (coefficient T) i)
  rw [coefficient, ← Finset.sum_filter, hi']
  let S := Finset.univ.filter fun g : Slots n k => orders g = orders f
  have he : ∑ g ∈ S, T g = ∑ _ ∈ S, T f :=
    Finset.sum_congr rfl fun g hg => hs g f (Finset.mem_filter.mp hg).2
  change ‖T f‖ ≤ ‖∑ g ∈ S, T g‖
  rw [he, Finset.sum_const, nsmul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) S.card)]
  apply le_mul_of_one_le_left (abs_nonneg _)
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact_mod_cast hcard

theorem norm_le (T : TensorSpace n k) (hs : SymmetricEntries T) :
    ‖T‖ ≤ Real.sqrt (Fintype.card (Slots n k)) * ‖coefficient T‖ := by
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _f : Slots n k, ‖coefficient T‖ ^ 2) := by
      exact Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (entry_le T hs i) _)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)]

/-- Recover a symmetric flattened tensor from all measured diagonal values.
The constant depends on the bank, dimension and degree only. -/
theorem reconstruct {k : ℕ} (hk : 2*k ≤ 4*m+2)
    (t : Fin (tensorCount m (n+1)) → ℝ)
    (ht : Function.Injective t) (hp : ∀ i, 0 < t i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : TensorSpace (n+1) k, SymmetricEntries T →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ i, |⟪tensorPower k (factor (tensorUnit n m (t i))),T⟫| ≤ δ) →
      ‖T‖ ≤ K * δ := by
  have hinj : Function.Injective (coord (n+1) k) :=
    Subtype.val_injective.comp (orderIndex _ _).injective
  have hdeg : ∀ i, ∑ l, coord (n+1) k i l = 2*k := by
    intro i
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (orderIndex (n+1) k i).property
    simp only [coord, ← hf]
    exact orders_degree f
  obtain ⟨L, hL, _⟩ := tensor_left_inverse hk (coord (n+1) k) hinj hdeg t ht hp
  refine ⟨Real.sqrt (Fintype.card (Slots (n+1) k)) * ‖L‖, by positivity, ?_⟩
  intro T hs δ hδ h
  let y := fun i => ⟪tensorPower k (factor (tensorUnit n m (t i))),T⟫
  have hy : ‖y‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).mpr fun i => by
    rw [Real.norm_eq_abs]; exact h i
  have he : L y = coefficient T := by
    specialize hL (coefficient T)
    simp only [polynomial_decomposition] at hL
    exact hL
  rw [mul_assoc]
  refine (norm_le T hs).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← he]
  exact (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

theorem diagonal_sum (k : ℕ) (D : Fin m → Vec n) (v : Vec n) :
    ⟪tensorPower k (factor v), tensorSum k (factor ∘ D)⟫ = projectedSum v D k := by
  simp only [projectedSum, tensorSum, inner_sum, tensor_inner, factor_inner, Function.comp_apply]

theorem reconstruct_power {k : ℕ} (hk : 2*k ≤ 4*m+2)
    (t : Fin (tensorCount m (n+1)) → ℝ)
    (ht : Function.Injective t) (hp : ∀ i, 0 < t i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (D D' : Fin m → Vec (n+1)) (δ : ℝ), 0 ≤ δ →
      (∀ i, |projectedSum (tensorUnit n m (t i)) D k -
        projectedSum (tensorUnit n m (t i)) D' k| ≤ δ) →
      ‖tensorSum k (factor ∘ D) - tensorSum k (factor ∘ D')‖ ≤ K * δ := by
  obtain ⟨K, hK, h⟩ := reconstruct hk t ht hp
  refine ⟨K, hK, fun D D' δ hδ hh => h _ ?_ δ hδ ?_⟩
  · intro f g hfg
    rw [PiLp.sub_apply, PiLp.sub_apply, symmetric_sum D k f g hfg, symmetric_sum D' k f g hfg]
  · intro i
    rw [inner_sub_right, diagonal_sum, diagonal_sum]
    exact hh i

/-- Use a single operator bound for all selected degrees. -/
theorem reconstruct_all (t : Fin (tensorCount m (n+1)) → ℝ)
    (ht : Function.Injective t) (hp : ∀ i, 0 < t i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ 2*m+1, ∀ (D D' : Fin m → Vec (n+1)) (δ : ℝ), 0 ≤ δ →
      (∀ i, |projectedSum (tensorUnit n m (t i)) D k -
        projectedSum (tensorUnit n m (t i)) D' k| ≤ δ) →
      ‖tensorSum k (factor ∘ D) - tensorSum k (factor ∘ D')‖ ≤ K * δ := by
  have haux := fun j : Fin (2*m+2) =>
    reconstruct_power (k := j.val) (by omega) t ht hp
  choose K hK he using haux
  refine ⟨∑ j, K j, Finset.sum_nonneg (fun j _ => hK j), ?_⟩
  intro k hk D D' δ hδ hdir
  exact (he ⟨k, Nat.lt_succ_of_le hk⟩ D D' δ hδ hdir).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun j _ => hK j) (mem_univ _)) hδ)

/-- Matching on the alternative bank from directional scalar power sums.
Neither a tensor discrepancy nor a projection witness is assumed. -/
theorem tensor_inverse {Θ F Y : Type*} [MetricSpace F] [MetricSpace Y]
    {g G E L : ℝ} (hm : 0 < m) (hg : 0 < g) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (t : Fin (tensorCount m (n+1)) → ℝ)
    (ht : Function.Injective t) (hp : ∀ i, 0 < t i)
    (D : Θ → Fin m → Vec (n+1)) (b : Θ → F) (T : Θ → Y) (gap : Θ → ℝ)
    (hD : ∀ θ j, ‖D θ j‖ ∈ Set.Icc g G)
    (hlift : ∀ θ u (π : Equiv.Perm (Fin m)) (R : ℝ),
      (∀ j, dist (factor (D θ j)) (factor (D u (π j))) ≤ R) → dist (T θ) (T u) ≤ L * R)
    (hgap : ∀ θ i j, i ≠ j → gap θ ≤ dist (factor (D θ i)) (factor (D θ j)))
    (hdir : ∀ θ u, ∃ k : Fin m → ℕ, (∀ j, 0 < k j) ∧
      (∀ j, k j ≤ 2*m+1) ∧ Function.Injective k ∧
      ∀ j i, |projectedSum (tensorUnit n m (t i)) (D θ) (k j) -
        projectedSum (tensorUnit n m (t i)) (D u) (k j)| ≤ E * dist (b θ) (b u)) :
    ∃ C : ℝ, 0 ≤ C ∧ Upper.Inverse b T gap m C := by
  obtain ⟨K, hK, h⟩ := reconstruct_all t ht hp
  refine inverse_from_tensors hm (Nat.succ_pos _) hg (mul_nonneg hK hE)
    hL D b T gap hD hlift hgap ?_
  intro θ u
  obtain ⟨k, hk, hk', hinj, he⟩ := hdir θ u
  refine ⟨k, hk, hk', hinj, fun j => ?_⟩
  rw [mul_assoc]
  exact h (k j) (hk' j) (D θ) (D u) _ (mul_nonneg hE dist_nonneg) (he j)

end Recovery

end Calibration.Tensor

namespace Calibration.TensorBank

open Calibration.Tensor Calibration.Cumulants MeasureTheory Directions Features Upper Set
open scoped NNReal RealInnerProductSpace

variable {Θ Y : Type*} {m n : ℕ}

abbrev Row (m n : ℕ) := Fin (tensorCount m (n+1))
abbrev Index (m n : ℕ) := Row m n × Fin (2 * 2^m - 1)

theorem index_card (m n : ℕ) :
    Fintype.card (Index m n) = (2 * 2^m - 1) * tensorCount m (n+1) := by
  simp [Index, Row, mul_comm]

def phase (c : ℝ) (t : Row m n → ℝ) (i : Index m n) (y : Vec (n+1)) :=
  Real.sqrt (2*c*((i.2.val+1 : ℕ) : ℝ)) * ⟪tensorUnit n m (t i.1),y⟫

theorem phase_measurable (c : ℝ) (t : Row m n → ℝ) (i : Index m n) :
    Measurable (phase c t i) := by
  have h : Continuous (phase c t i) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  exact h.measurable

def squares (v : Vec (n+1)) (D : Fin m → Vec (n+1)) (i : Fin m) : ℝ≥0 :=
  ⟨⟪v,D i⟫^2, sq_nonneg _⟩

def bank (μ : Θ → Measure (Vec (n+1))) (c : ℝ) (t : Row m n → ℝ) :=
  population μ (cosine (phase c t))

/-- Conditional projected variance in the active state s is
d θ r plus the sum of squared atom projections in s. -/
def Projected (μ : Θ → Measure (Vec (n+1))) (t : Row m n → ℝ)
    (D : Θ → Fin m → Vec (n+1)) (p : Θ → ℝ) (d : Θ → Row m n → ℝ≥0) : Prop :=
  ∀ θ r, (μ θ).map (fun y => ⟪tensorUnit n m (t r),y⟫) =
    mixture (p θ) (d θ r) (squares (tensorUnit n m (t r)) (D θ))

variable {μ : Θ → Measure (Vec (n+1))} {t : Row m n → ℝ}
  {D : Θ → Fin m → Vec (n+1)} {p : Θ → ℝ} {d : Θ → Row m n → ℝ≥0}
  {P : Set ℝ} {g G L c Λ : ℝ}

theorem bank_eq (hmix : Projected μ t D p d) (θ : Θ) (hp : p θ ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ c) (r : Row m n) (i : Fin (2 * 2^m - 1)) :
    bank μ c t θ (r,i) =
      Variance.feature c (atoms (p θ) (d θ r) (squares (tensorUnit n m (t r)) (D θ))) (i.val+1) :=
  projection_identity (μ θ) (continuous_const.inner continuous_id).measurable
    hp.1.le hp.2.le hc (d θ r) (squares (tensorUnit n m (t r)) (D θ)) (hmix θ r) _

theorem bank_close (hmix : Projected μ t D p d) (hc : 0 ≤ c)
    {θ u : Θ} (hp : p θ ∈ Ioo (0:ℝ) 1) (hp' : p u ∈ Ioo (0:ℝ) 1) (r : Row m n) :
    let v := tensorUnit n m (t r)
    Variance.Close (atoms (p θ) (d θ r) (squares v (D θ)))
      (atoms (p u) (d u r) (squares v (D u))) (2^m) c (dist (bank μ c t θ) (bank μ c t u)) := by
  intro v l hl hl'
  let i : Fin (2 * 2^m - 1) := ⟨l-1,by omega⟩
  have he : i.val + 1 = l := Nat.sub_add_cancel hl
  have h := dist_le_pi_dist (bank μ c t θ) (bank μ c t u) (r,i)
  rw [Real.dist_eq, bank_eq hmix θ hp hc, bank_eq hmix u hp' hc, he] at h
  exact h

theorem bank_continuous [TopologicalSpace Θ] (hmix : Projected μ t D p d)
    (hp : ∀ θ, p θ ∈ Ioo (0:ℝ) 1) (hc : 0 ≤ c)
    (hD : ∀ i, Continuous (fun θ => D θ i)) (hact : Continuous p)
    (hd : ∀ r, Continuous (fun θ => (d θ r : ℝ))) :
    Continuous (bank μ c t) := by
  apply continuous_pi
  rintro ⟨r,i⟩
  simp_rw [bank_eq hmix _ (hp _) hc, Variance.feature, atom_eval]
  apply continuous_finset_sum
  intro s _
  have hw : Continuous (fun θ => weight (p θ) s) :=
    (hact.pow _).mul ((continuous_const.sub hact).pow _)
  have hv : Continuous (fun θ => value (d θ r) (squares (tensorUnit n m (t r)) (D θ)) s) := by
    simp only [value,variance,NNReal.coe_add,NNReal.coe_sum]
    apply (hd r).add
    apply continuous_finset_sum
    intro j _
    exact (continuous_const.inner (hD j)).pow 2
  exact hw.mul (Real.continuous_exp.comp (continuous_const.mul hv).neg)

theorem variance_bound {β : ℝ} {a : Fin m → ℝ≥0} {d : ℝ≥0}
    (ha : ∀ i, (a i : ℝ) ∈ Icc β (G^2)) (hd : (d : ℝ) ≤ Λ) :
    (d : ℝ) + ∑ i, (a i : ℝ) ≤ 1 + |Λ| + (m : ℝ) * G^2 := by
  apply add_le_add (hd.trans ((le_abs_self Λ).trans (le_add_of_nonneg_left zero_le_one)))
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ha i).2)).trans_eq (by simp)

theorem activation {P : Set ℝ} (hP : IsCompact P) (hne : P.Nonempty)
    (hp : P ⊆ Ioo (0 : ℝ) 1) (hm : 0 < m) (hn : 0 < n)
    (hg : 0 < g) (hc : 0 < c) (ht : Function.Injective t) (hz : ∀ i, 0 < t i)
    (hD : ∀ θ j, ‖D θ j‖ ∈ Icc g G) (hact : ∀ θ, p θ ∈ P)
    (hd : ∀ θ r, (d θ r : ℝ) ≤ Λ) (hmix : Projected μ t D p d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ u, |p θ - p u| ≤ C * dist (bank μ c t θ) (bank μ c t u) := by
  obtain ⟨p₀,hp₀,hmax⟩ := hP.exists_isMaxOn hne continuousOn_id
  obtain ⟨β,hβ,hdir⟩ := informative_row hm hn t ht hz
  have hb : 0 < 1-p₀ := sub_pos.mpr (hp hp₀).2
  have hf (θ : Θ) : 1-p₀ ≤ 1-p θ := sub_le_sub_left (hmax (hact θ)) _
  obtain ⟨C,hC,hu⟩ := Variance.activation_from_radial hc
    (show 0 < 1 + |Λ| + (m : ℝ) * G^2 by positivity)
    (show 0 < β^2*g^2 by positivity) (pow_pos hb m) hb (2^m) (m-1)
  refine ⟨C,hC,fun θ u => ?_⟩
  obtain ⟨r,_,ha,ha'⟩ := hdir g G hg (D θ) (D u) (hD θ) (hD u)
  let v := tensorUnit n m (t r)
  have hvalid (x : Θ) (hx : ∀ i, ⟪v,D x i⟫ ^ 2 ∈ Icc (β^2*g^2) (G^2)) :=
    atom_valid (hp (hact x)).1.le (hp (hact x)).2.le (d x r) (squares v (D x))
      (pow_le_pow_left₀ hb.le (hf x) m)
      (variance_bound (a := squares v (D x)) (β := β^2*g^2) (G := G) hx (hd x r))
      (fun i => (hx i).1)
  exact hu _ _ (hvalid θ ha) (hvalid u ha') _ _ _ (hf θ) (hf u)
    (by rw [Nat.sub_add_cancel hm];rfl) (by rw [Nat.sub_add_cancel hm];rfl) dist_nonneg
    (bank_close hmix hc.le (hp (hact θ)) (hp (hact u)) r)


variable [MetricSpace Y] {T : Θ → Y} {gap : Θ → ℝ}

/-- Lift the uniform selected power sums to both inverse branches, including
the case of exact repeats in either dictionary. -/
theorem inverse (hP : IsCompact P) (hne : P.Nonempty)
    (hp : P ⊆ Ioo (0 : ℝ) 1) (hm : 0 < m) (hn : 0 < n)
    (hg : 0 < g) (hc : 0 < c) (ht : Function.Injective t) (hz : ∀ i, 0 < t i)
    (hD : ∀ θ j, ‖D θ j‖ ∈ Icc g G) (hact : ∀ θ, p θ ∈ P)
    (hd : ∀ θ r, (d θ r : ℝ) ≤ Λ) (hmix : Projected μ t D p d)
    (hL : 0 ≤ L)
    (hlift : ∀ θ u (π : Equiv.Perm (Fin m)) (R : ℝ),
      (∀ j, dist (factor (D θ j)) (factor (D u (π j))) ≤ R) → dist (T θ) (T u) ≤ L * R)
    (hgap : ∀ θ i j, i ≠ j → gap θ ≤ dist (factor (D θ i)) (factor (D θ j)))
    : ∃ C : ℝ, 0 < C ∧ Inverse (bank μ c t) T gap m C := by
  let H := 1 + |Λ| + (m : ℝ) * G^2
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨D₀,hD₀,hprob⟩ := activation hP hne hp hm hn hg hc ht hz hD hact hd hmix
  obtain ⟨C,hC,hcum⟩ := Recurrence.scaled_discrepancy (m := m) hc hH (2*m+1)
  obtain ⟨E,hE,hs⟩ := selected_bound hP hne hp m
    (B := (m:ℝ) * (max 1 H)^(2*m+1)) (by positivity) hC hD₀
  have hsel : ∀ θ u, ∃ k : Fin m → ℕ, (∀ j, 0 < k j) ∧
      (∀ j, k j ≤ 2*m+1) ∧ Function.Injective k ∧
      ∀ j i, |Matching.projectedSum (tensorUnit n m (t i)) (D θ) (k j) -
        Matching.projectedSum (tensorUnit n m (t i)) (D u) (k j)| ≤
          E * dist (bank μ c t θ) (bank μ c t u) := by
    intro θ u
    let k : Fin m → ℕ := fun j => chooseOrder (j.val+1) (p θ)
    have hk (j : Fin m) : 2 ≤ k j ∧ 2 * k j ≤ 4*m+2 :=
      choice_bounds (Nat.succ_pos _) j.isLt (p θ)
    refine ⟨k,fun j => by have := hk j; omega,fun j => by have := hk j; omega,?_,?_⟩
    · intro i j hij
      exact Fin.ext (Nat.succ.inj ((choice_strictMono (p θ)).injective hij))
    intro j i
    let v := tensorUnit n m (t i)
    have ha (x : Θ) (l : Fin m) : ((squares v (D x) l) : ℝ) ∈ Icc 0 (G^2) := by
      refine ⟨sq_nonneg _,?_⟩
      have h := abs_real_inner_le_norm v (D x l)
      rw [show ‖v‖ = 1 from tensorUnit_norm _ _ _,one_mul] at h
      change ⟪v,D x l⟫^2 ≤ G^2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (hD x l).2) _
    let X : Θ → Recurrence.Direction m H := fun x =>
      ⟨p x, d x i, squares v (D x), hp (hact x), variance_bound (ha x) (hd x i)⟩
    have hpr := hprob θ u
    rw [abs_sub_comm] at hpr
    exact hs _ (hact θ) _ (hact u) _ (Recurrence.sums (X θ)) (Recurrence.sums (X u))
      hpr (fun _ _ h => Recurrence.sum_bound _ h)
      (hcum (X θ) (X u) _ dist_nonneg
        (bank_close hmix hc.le (hp (hact θ)) (hp (hact u)) i))
      (j.val+1) (Nat.succ_pos _) j.isLt
  obtain ⟨K,hK,hi⟩ := tensor_inverse hm hg hE hL t ht hz D (bank μ c t) T gap hD hlift hgap hsel
  refine ⟨K+1,by positivity,⟨?_,?_⟩⟩
  · intro θ u
    exact (hi.holder θ u).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · intro θ hθ u
    exact (hi.linear θ hθ u).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hθ.le _)) dist_nonneg)

end Calibration.TensorBank
