import Calibration.Matching
import Calibration.Recurrence

/-!
# From projected mixture laws to the direct-bank inverse
The model hypothesis specifies each measured one-dimensional marginal. It
does not impose any independence among different projections of the same
observation. All constants are obtained before the pair of dictionaries.
-/

noncomputable section
namespace Calibration.Direct

open MeasureTheory Directions Features Upper Set
open scoped NNReal RealInnerProductSpace

variable {Θ Y : Type*} {m n : ℕ}

abbrev Row (m n : ℕ) := Fin (directCount m n)
abbrev Index (m n : ℕ) := Row m n × Fin (2 * 2^m - 1)

theorem index_card (m n : ℕ) :
    Fintype.card (Index m n) = (2 * 2^m - 1) * directCount m n := by
  simp [Index, Row, mul_comm]

theorem index_nonempty (m n : ℕ) : Nonempty (Index m n) := by
  have h : 0 < (2:ℕ)^m := by positivity
  exact ⟨⟨⟨0, Nat.succ_pos _⟩,⟨0,by omega⟩⟩⟩

def phase (c : ℝ) (t : Row m n → ℝ) (i : Index m n) (y : Vec n) :=
  Real.sqrt (2*c*((i.2.val+1 : ℕ) : ℝ)) * ⟪unitRow n (t i.1),y⟫

theorem phase_measurable (c : ℝ) (t : Row m n → ℝ) (i : Index m n) :
    Measurable (phase c t i) := by
  have h : Continuous (phase c t i) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  exact h.measurable

def squares (v : Vec n) (D : Fin m → Vec n) (i : Fin m) : ℝ≥0 :=
  ⟨⟪v,D i⟫^2, sq_nonneg _⟩

def bank (μ : Θ → Measure (Vec n)) (c : ℝ) (t : Row m n → ℝ) :=
  population μ (cosine (phase c t))

/-- Conditional projected variance in the active state s is
d θ r plus the sum of squared atom projections in s. -/
def Projected (μ : Θ → Measure (Vec n)) (t : Row m n → ℝ)
    (D : Θ → Fin m → Vec n) (p : Θ → ℝ) (d : Θ → Row m n → ℝ≥0) : Prop :=
  ∀ θ r, (μ θ).map (fun y => ⟪unitRow n (t r),y⟫) =
    mixture (p θ) (d θ r) (squares (unitRow n (t r)) (D θ))

variable {μ : Θ → Measure (Vec n)} {t : Row m n → ℝ}
  {D : Θ → Fin m → Vec n} {p : Θ → ℝ} {d : Θ → Row m n → ℝ≥0}
  {P : Set ℝ} {g G L c Λ : ℝ}

theorem bank_eq (hmix : Projected μ t D p d) (θ : Θ) (hp : p θ ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ c) (r : Row m n) (i : Fin (2 * 2^m - 1)) :
    bank μ c t θ (r,i) =
      Variance.feature c (atoms (p θ) (d θ r) (squares (unitRow n (t r)) (D θ))) (i.val+1) :=
  projection_identity (μ θ) (continuous_const.inner continuous_id).measurable
    hp.1.le hp.2.le hc (d θ r) (squares (unitRow n (t r)) (D θ)) (hmix θ r) _

theorem bank_close (hmix : Projected μ t D p d) (hc : 0 ≤ c)
    {θ u : Θ} (hp : p θ ∈ Ioo (0:ℝ) 1) (hp' : p u ∈ Ioo (0:ℝ) 1) (r : Row m n) :
    let v := unitRow n (t r)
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
  have hv : Continuous (fun θ => value (d θ r) (squares (unitRow n (t r)) (D θ)) s) := by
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
    (hg : 0 < g) (hc : 0 < c) (ht : Function.Injective t)
    (hD : ∀ θ j, ‖D θ j‖ ∈ Icc g G) (hact : ∀ θ, p θ ∈ P)
    (hd : ∀ θ r, (d θ r : ℝ) ≤ Λ) (hmix : Projected μ t D p d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ u, |p θ - p u| ≤ C * dist (bank μ c t θ) (bank μ c t u) := by
  obtain ⟨p₀,hp₀,hmax⟩ := hP.exists_isMaxOn hne continuousOn_id
  obtain ⟨β,hβ,hdir⟩ := direct_bank hn hm ht
  have hb : 0 < 1-p₀ := sub_pos.mpr (hp hp₀).2
  have hf (θ : Θ) : 1-p₀ ≤ 1-p θ := sub_le_sub_left (hmax (hact θ)) _
  obtain ⟨C,hC,hu⟩ := Variance.activation_from_radial hc
    (show 0 < 1 + |Λ| + (m : ℝ) * G^2 by positivity)
    (show 0 < β^2*g^2 by positivity) (pow_pos hb m) hb (2^m) (m-1)
  refine ⟨C,hC,fun θ u => ?_⟩
  obtain ⟨r,_,ha,ha',_⟩ := hdir g G hg (D θ) (D u) (hD θ) (hD u)
  let v := unitRow n (t r)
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
    (hg : 0 < g) (hc : 0 < c) (ht : Function.Injective t)
    (hD : ∀ θ j, ‖D θ j‖ ∈ Icc g G) (hact : ∀ θ, p θ ∈ P)
    (hd : ∀ θ r, (d θ r : ℝ) ≤ Λ) (hmix : Projected μ t D p d)
    (hL : 0 ≤ L)
    (hlift : ∀ θ u (π : Equiv.Perm (Fin m)) (R : ℝ),
      (∀ j, dist (factor (D θ j)) (factor (D u (π j))) ≤ R) → dist (T θ) (T u) ≤ L * R)
    (hgap : ∀ θ i j, i ≠ j → gap θ ≤ dist (factor (D θ i)) (factor (D θ j)))
    : ∃ C : ℝ, 0 < C ∧ Inverse (bank μ c t) T gap m C := by
  obtain ⟨p₀,hp₀,hmax⟩ := hP.exists_isMaxOn hne continuousOn_id
  obtain ⟨β,hβ,hdir⟩ := direct_bank hn hm ht
  have hb : 0 < 1-p₀ := sub_pos.mpr (hp hp₀).2
  have hf (θ : Θ) : 1-p₀ ≤ 1-p θ := sub_le_sub_left (hmax (hact θ)) _
  obtain ⟨E,hE,hs⟩ := Recurrence.selected_moments hP hne hp hc
    (show 0 < 1 + |Λ| + (m : ℝ) * G^2 by positivity)
    (show 0 < β^2*g^2 by positivity) hb m hm
  have hproj : ∀ θ u, ∃ (a a' : Fin m → ℝ) (k : Fin m → ℕ),
      (∀ j, 0 < k j) ∧ (∀ j, k j ≤ 2*m+1) ∧ Function.Injective k ∧
      (∀ j, a j ∈ Icc (β^2*g^2) (G^2)) ∧ (∀ j, a' j ∈ Icc (β^2*g^2) (G^2)) ∧
      (∀ i j, β^2 * dist (factor (D θ i)) (factor (D u j)) ≤ |a i - a' j|) ∧
      (∀ r, |(∑ j, a j ^ k r) - (∑ j, a' j ^ k r)| ≤ E * dist (bank μ c t θ) (bank μ c t u)) := by
    intro θ u
    obtain ⟨r,_,ha,ha',hedge⟩ := hdir g G hg (D θ) (D u) (hD θ) (hD u)
    let v := unitRow n (t r)
    let a := squares v (D θ)
    let a' := squares v (D u)
    obtain ⟨k,hk,hk',hinj,hkδ⟩ := hs _ _ (d θ r) (d u r) a a' (hact θ) (hact u) (hf θ) (hf u)
      (variance_bound (a := a) (β := β^2*g^2) (G := G) ha (hd θ r))
      (variance_bound (a := a') (β := β^2*g^2) (G := G) ha' (hd u r))
      (fun i => (ha i).1) (fun i => (ha' i).1)
      _ dist_nonneg (bank_close hmix hc.le (hp (hact θ)) (hp (hact u)) r)
    exact ⟨(fun j => a j), (fun j => a' j), k, hk, hk', hinj, ha, ha', hedge, hkδ⟩
  obtain ⟨C,hC,hi⟩ := Matching.inverse_from_projections (lo := β^2*g^2)
    (hi := G^2) (κ := β^2) hm (by positivity) (by positivity) hE hL
    (fun θ i => factor (D θ i)) (bank μ c t) T gap hlift hgap hproj
  refine ⟨C+1,by positivity,⟨?_,?_⟩⟩
  · intro θ u
    exact (hi.holder θ u).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · intro θ hθ u
    exact (hi.linear θ hθ u).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hθ.le _)) dist_nonneg)

end Calibration.Direct
