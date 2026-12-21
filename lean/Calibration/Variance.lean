import Calibration.Cumulants

/-!
# Variance moments from the radial feature bank

The inputs are finite conditional variance laws and discrepancies of their
Laplace transforms at the indicated radial orders. Identifying these inputs
with population cosine observations requires the conditional Gaussian law.
-/

noncomputable section
namespace Calibration.Variance
open Calibration.Moments Set

private theorem finite_bound {M : ℕ} {G : ℕ → ℝ → ℝ} {a : ℝ}
    (hc : ∀ i ≤ M, ContinuousOn (G i) (Icc a 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ M, ∀ x ∈ Icc a 1, |G i x| ≤ B := by
  induction M with
  | zero =>
    obtain ⟨B, h⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc 0 le_rfl)
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro i hi x hx
    rw [Nat.eq_zero_of_le_zero hi, ← Real.norm_eq_abs]
    exact (h x hx).trans (le_max_right _ _)
  | succ M ih =>
    obtain ⟨B, hb, h⟩ := ih (fun i hi => hc i (by omega))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc (M+1) le_rfl)
    refine ⟨max B C, hb.trans (le_max_left _ _), ?_⟩
    intro i hi x hx
    by_cases he : i = M+1
    · rw [he, ← Real.norm_eq_abs]; exact (hC x hx).trans (le_max_right _ _)
    · exact (h i (by omega) x hx).trans (le_max_left _ _)

/-- Supply all the bounded derivative data of Lemma (lem:interp) from C^M. -/
theorem jet_of_smooth {a : ℝ} {f : ℝ → ℝ} {M : ℕ} (ha : a < 1)
    (hf : ContDiffOn ℝ M f (Icc a 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ Jet (fun i => iteratedDerivWithin i f (Icc a 1)) M a B := by
  have hu := uniqueDiffOn_Icc ha
  have hc : ∀ i ≤ M, ContinuousOn (iteratedDerivWithin i f (Icc a 1)) (Icc a 1) :=
    fun i hi => hf.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hi) hu
  obtain ⟨B, hb, h⟩ := finite_bound (G := fun i => iteratedDerivWithin i f (Icc a 1)) hc
  refine ⟨B, hb, hc, ?_, h⟩
  intro i hi x hx
  rw [iteratedDerivWithin_succ]
  exact ((hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hi) hu)
    x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Uniformity precedes the quantification over the two laws and tolerances. -/
theorem smooth_interp {a : ℝ} {f : ℝ → ℝ} {K : ℕ} (ha : 0 ≤ a) (ha' : a < 1)
    (hf : ContDiffOn ℝ (2*K-1 : ℕ) f (Icc a 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : Law, ∀ η : ℝ, 0 ≤ η →
      μ.tail.length + 1 ≤ K → ν.tail.length + 1 ≤ K →
      (∀ x ∈ μ.t :: μ.tail, x ∈ Icc a 1) →
      (∀ x ∈ ν.t :: ν.tail, x ∈ Icc a 1) →
      μ.eval (fun _ => 1) = ν.eval (fun _ => 1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 2*K-1 → |μ.moment j - ν.moment j| ≤ η) →
      |μ.eval f - ν.eval f| ≤ C * η := by
  obtain ⟨B, hB, h⟩ := jet_of_smooth ha' hf
  refine ⟨((2*K : ℕ) : ℝ) * B * 2^(2*K-1), by positivity, ?_⟩
  intro μ ν η hη hm hn hi hi' he ht
  simpa only [iteratedDerivWithin_zero] using lemma_interp μ ν h ha hB hη hm hn hi hi' he ht

/-- Includes all the atoms, allowing zero weights and repeated locations. -/
structure Bounded (μ : Law) (K : ℕ) (H : ℝ) : Prop where
  size : μ.tail.length + 1 ≤ K
  support : ∀ x ∈ μ.t :: μ.tail, x ∈ Icc (0:ℝ) H
  total : μ.eval (fun _ => 1) = 1

theorem bounded_of_valid {μ : Law} {K : ℕ} {H δ w₀ : ℝ}
    (hm : Valid μ K H δ w₀) (hd : 0 < δ) : Bounded μ K H := by
  refine ⟨hm.size, ?_, hm.total⟩
  intro x hx
  rcases List.mem_cons.mp hx with he | he
  · subst x; exact ⟨hm.t_lo, hm.t_hi⟩
  · exact ⟨(add_nonneg hm.t_lo hd.le).trans (hm.tail_lo x he), hm.tail_hi x he⟩

def radial (c x : ℝ) := Real.exp (-(c*x))
def inverse (c y : ℝ) := -Real.log y / c

theorem inverse_radial {c : ℝ} (hc : 0 < c) (x : ℝ) : inverse c (radial c x) = x := by
  rw [inverse, radial, Real.log_exp, neg_neg, mul_div_cancel_left₀ _ hc.ne']

def push (c : ℝ) (μ : Law) : Law :=
  ⟨radial c μ.t, μ.w, μ.tail.map (radial c), fun y => μ.weight (inverse c y)⟩

theorem push_eval {c : ℝ} (hc : 0 < c) (μ : Law) (f : ℝ → ℝ) :
    (push c μ).eval f = μ.eval (fun x => f (radial c x)) := by
  have h (s : List ℝ) : weighted (fun y => μ.weight (inverse c y)) f (s.map (radial c)) =
      weighted μ.weight (fun x => f (radial c x)) s := by
    induction s with
    | nil => rfl
    | cons u us ih => simp only [List.map_cons, weighted, inverse_radial hc, ih]
  simp only [push, Law.eval, h]

theorem push_support {c H : ℝ} {K : ℕ} {μ : Law} (hc : 0 < c)
    (hm : Bounded μ K H) :
    ∀ y ∈ (push c μ).t :: (push c μ).tail, y ∈ Icc (radial c H) 1 := by
  intro y hy
  change y ∈ (μ.t :: μ.tail).map (radial c) at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hx₀, hx₁⟩ := hm.support x hx
  exact ⟨Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx₁ hc.le)),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hx₀))⟩

/-- Radial population feature written as a finite Laplace average. -/
def feature (c : ℝ) (μ : Law) (j : ℕ) : ℝ :=
  μ.eval (fun x => Real.exp (-(c * (j:ℝ) * x)))

theorem push_moment {c : ℝ} (hc : 0 < c) (μ : Law) (j : ℕ) :
    (push c μ).moment j = feature c μ j := by
  rw [Law.moment, push_eval hc, feature]
  congr 1
  funext x
  rw [radial, ← Real.exp_nat_mul]
  congr 1
  ring

def Close (μ ν : Law) (K : ℕ) (c η : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2*K-1 → |feature c μ j - feature c ν j| ≤ η

/-- Equation (eq:moment), with no separation between variance support points. -/
theorem moment_lift {c H : ℝ} (hc : 0 < c) (hH : 0 < H) (K q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : Law, Bounded μ K H → Bounded ν K H →
      ∀ η : ℝ, 0 ≤ η → Close μ ν K c η → |μ.moment q - ν.moment q| ≤ C * η := by
  have ha : 0 < radial c H := Real.exp_pos _
  have ha' : radial c H < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc hH))
  let f := fun y => (inverse c y)^q
  have hf : ContDiffOn ℝ (2*K-1 : ℕ) f (Icc (radial c H) 1) := by
    have hi : ContDiffOn ℝ (2*K-1 : ℕ) (fun x : ℝ => x) (Icc (radial c H) 1) :=
      contDiffOn_id
    exact ((hi.log fun x hx => (ha.trans_le hx.1).ne').neg.div_const c).pow _
  obtain ⟨C, hC, h⟩ := smooth_interp ha.le ha' hf
  refine ⟨C, hC, ?_⟩
  intro μ ν hm hn η hη hclose
  have he : (push c μ).eval (fun _ => 1) = (push c ν).eval (fun _ => 1) := by
    rw [push_eval hc, push_eval hc, hm.total, hn.total]
  have ht : ∀ j : ℕ, 1 ≤ j → j ≤ 2*K-1 →
      |(push c μ).moment j - (push c ν).moment j| ≤ η := by
    intro j hj hk
    rw [push_moment hc, push_moment hc]
    exact hclose j hj hk
  have hu := h (push c μ) (push c ν) η hη
    (by simpa [push] using hm.size) (by simpa [push] using hn.size)
    (push_support hc hm) (push_support hc hn) he ht
  simpa only [push_eval hc, f, inverse_radial hc, Law.moment] using hu

theorem uniform_moment_lift {c H : ℝ} (hc : 0 < c) (hH : 0 < H) (K M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : Law, Bounded μ K H → Bounded ν K H →
      ∀ η : ℝ, 0 ≤ η → Close μ ν K c η →
      ∀ j ≤ M, |μ.moment j - ν.moment j| ≤ C * η := by
  induction M with
  | zero =>
    obtain ⟨C, hC, h⟩ := moment_lift hc hH K 0
    refine ⟨C, hC, ?_⟩
    intro μ ν hm hn η hη hclose j hj
    rw [Nat.eq_zero_of_le_zero hj]; exact h μ ν hm hn η hη hclose
  | succ M ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, _, hd⟩ := moment_lift hc hH K (M+1)
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    intro μ ν hm hn η hη hclose j hj
    by_cases he : j = M+1
    · subst j
      exact (hd μ ν hm hn η hη hclose).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hη)
    · exact (h μ ν hm hn η hη hclose j (by omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hη)

/-- Activation stability directly from a radial bank and the all-inactive
weight identities. All constants are chosen before the pair of laws. -/
theorem activation_from_radial {c H δ w₀ b : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hd : 0 < δ) (hw : 0 < w₀) (hb : 0 < b) (K k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : Law, Valid μ K H δ w₀ → Valid ν K H δ w₀ →
      ∀ p p' η : ℝ, b ≤ 1-p → b ≤ 1-p' →
      μ.w = (1-p)^(k+1) → ν.w = (1-p')^(k+1) →
      0 ≤ η → Close μ ν K c η → |p - p'| ≤ C * η := by
  obtain ⟨D, hD, h⟩ := uniform_moment_lift hc hH K (2*K-1)
  refine ⟨max 0 ((Cmin K H δ w₀ / b^k) * D), le_max_left _ _, ?_⟩
  intro μ ν hm hn p p' η hp hp' he he' hη hclose
  have hup := h μ ν (bounded_of_valid hm hd) (bounded_of_valid hn hd) η hη hclose
  refine (activation_bound hm hn hd hw (mul_nonneg hD hη)
    (fun j _ hj => hup j hj) hb hp hp' he he').trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hη

end Calibration.Variance
