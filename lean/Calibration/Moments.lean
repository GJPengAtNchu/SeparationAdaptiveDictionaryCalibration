import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite atomic moments and the isolated minimum

This module treats the finite laws of the directional variances in Section 3.
The minimum is recorded separately from the other atoms. The proof of
`isolated_minimum` uses a product of single factors `u - x`. At the smaller
minimum each factor is positive, so squaring is unnecessary. In particular
`2*K - 1` positive moments suffice for this finite-sum version of Lemma
`lem:min`. The two supports can overlap. Neither the constants nor the
hypotheses require a gap between any two nonminimal atoms.
-/

noncomputable section

namespace Calibration.Moments

/-- Finite support, with an explicitly distinguished atom. -/
structure Law where
  t : ℝ
  w : ℝ
  tail : List ℝ
  weight : ℝ → ℝ

/-- Finite sum of weighted function values on a list of atoms. -/
def weighted (w f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | u :: us => w u * f u + weighted w f us

def Law.eval (μ : Law) (f : ℝ → ℝ) : ℝ :=
  μ.w * f μ.t + weighted μ.weight f μ.tail

def Law.moment (μ : Law) (j : ℕ) : ℝ := μ.eval (fun x => x ^ j)

/-- Finite probability law on [0,H], with minimum mass at least w₀ and
an isolation gap δ. We explicitly retain the consequence w ≤ 1. -/
structure Valid (μ : Law) (K : ℕ) (H δ w₀ : ℝ) : Prop where
  size : μ.tail.length + 1 ≤ K
  t_lo : 0 ≤ μ.t
  t_hi : μ.t ≤ H
  w_lo : w₀ ≤ μ.w
  w_hi : μ.w ≤ 1
  tail_lo : ∀ u ∈ μ.tail, μ.t + δ ≤ u
  tail_hi : ∀ u ∈ μ.tail, u ≤ H
  tail_nonneg : ∀ u ∈ μ.tail, 0 ≤ μ.weight u
  total : μ.eval (fun _ => 1) = 1

/-- A product with one linear factor per root, allowing repetitions. -/
def Q : List ℝ → ℝ → ℝ
  | [], _ => 1
  | u :: us, x => (u - x) * Q us x

theorem Q_zero {x : ℝ} {s : List ℝ} (hx : x ∈ s) : Q s x = 0 := by
  induction s with
  | nil => simp at hx
  | cons u us ih =>
    rcases List.mem_cons.mp hx with h | h
    · simp [Q, h]
    · simp [Q, ih h]

theorem Q_lower {s : List ℝ} {t δ : ℝ} (hd : 0 < δ)
    (hs : ∀ u ∈ s, t + δ ≤ u) : (min 1 δ) ^ s.length ≤ Q s t := by
  induction s with
  | nil => simp [Q]
  | cons u us ih =>
    rw [Q, List.length_cons, pow_succ', mul_comm (u - t)]
    rw [mul_comm (min 1 δ)]
    have h : min 1 δ ≤ u - t :=
      (min_le_right _ _).trans (by linarith [hs u (by simp)])
    have hp : 0 ≤ min 1 δ := le_min (by norm_num) hd.le
    exact mul_le_mul (ih fun a ha => hs a (by simp [ha])) h hp
      ((pow_nonneg hp _).trans (ih fun a ha => hs a (by simp [ha])))

private theorem abs_gap {x u H : ℝ} (hx : 0 ≤ x) (hX : x ≤ H)
    (hu : 0 ≤ u) (hU : u ≤ H) : |u - x| ≤ H := by
  rw [abs_le]
  constructor <;> linarith

theorem Q_upper {s : List ℝ} {x H : ℝ}
    (hx : 0 ≤ x) (hX : x ≤ H) (hs : ∀ u ∈ s, 0 ≤ u ∧ u ≤ H) :
    |Q s x| ≤ (H + 1) ^ s.length := by
  induction s with
  | nil => simp [Q]
  | cons u us ih =>
    obtain ⟨hu, hU⟩ := hs u (by simp)
    rw [Q, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul ((abs_gap hx hX hu hU).trans (by linarith))
      (ih fun a ha => hs a (by simp [ha])) (abs_nonneg _) (by linarith)

/-- A uniform Lipschitz constant, obtained directly by telescoping factors. -/
theorem Q_lipschitz {s : List ℝ} {x y H : ℝ}
    (hx : 0 ≤ x) (hX : x ≤ H) (hy : 0 ≤ y) (hY : y ≤ H)
    (hs : ∀ u ∈ s, 0 ≤ u ∧ u ≤ H) :
    |Q s x - Q s y| ≤ (H + 1) ^ s.length * |x - y| := by
  induction s with
  | nil => simp [Q]
  | cons u us ih =>
    obtain ⟨hu, hU⟩ := hs u (by simp)
    have htail : ∀ a ∈ us, 0 ≤ a ∧ a ≤ H := fun a ha => hs a (by simp [ha])
    calc
      |Q (u :: us) x - Q (u :: us) y|
          = |(u - x) * (Q us x - Q us y) - Q us y * (x - y)| := by
              rw [Q, Q]; congr 1; ring
      _ ≤ |(u - x) * (Q us x - Q us y)| + |Q us y * (x - y)| := abs_sub _ _
      _ ≤ H * ((H + 1) ^ us.length * |x - y|) +
          (H + 1) ^ us.length * |x - y| := by
            rw [abs_mul, abs_mul]
            exact add_le_add
              (mul_le_mul (abs_gap hx hX hu hU) (ih htail) (abs_nonneg _) (hx.trans hX))
              (mul_le_mul_of_nonneg_right (Q_upper hy hY htail) (abs_nonneg _))
      _ = (H + 1) ^ (u :: us).length * |x - y| := by
            rw [List.length_cons, pow_succ]; ring

private theorem weighted_step (s : List ℝ) (a : ℝ) (w f : ℝ → ℝ) :
    weighted w (fun x => (a - x) * f x) s =
      a * weighted w f s - weighted w (fun x => f x * x) s := by
  induction s with
  | nil => simp [weighted]
  | cons u us ih => simp only [weighted, ih]; ring

theorem eval_step (μ : Law) (a : ℝ) (f : ℝ → ℝ) :
    μ.eval (fun x => (a - x) * f x) =
      a * μ.eval f - μ.eval (fun x => f x * x) := by
  unfold Law.eval
  rw [weighted_step]; ring

private theorem weighted_zero {s : List ℝ} (w f : ℝ → ℝ) (hf : ∀ x ∈ s, f x = 0) :
    weighted w f s = 0 := by
  induction s with
  | nil => rfl
  | cons u us ih =>
    simp only [weighted, hf u (by simp), mul_zero, zero_add]
    exact ih fun x hx => hf x (by simp [hx])

theorem eval_Q (μ : Law) {s : List ℝ} (h : ∀ x ∈ μ.tail, x ∈ s) :
    μ.eval (Q s) = μ.w * Q s μ.t := by
  unfold Law.eval
  rw [weighted_zero _ _ (fun x hx => Q_zero (h x hx)), add_zero]

/-- Multiplying a monomial by the root factors costs at most (1+H)
per factor in the moment bound. The argument also applies to signed weights. -/
theorem moment_test (μ ν : Law) {H η : ℝ} {M : ℕ} (hH : 0 ≤ H)
    (h : ∀ j : ℕ, j ≤ M → |μ.moment j - ν.moment j| ≤ η)
    {s : List ℝ} (hs : ∀ u ∈ s, 0 ≤ u ∧ u ≤ H) {j : ℕ}
    (hj : s.length + j ≤ M) :
    |μ.eval (fun x => Q s x * x ^ j) - ν.eval (fun x => Q s x * x ^ j)| ≤
      (H + 1) ^ s.length * η := by
  induction s generalizing j with
  | nil =>
    simp only [List.length_nil, zero_add] at hj
    simpa [Q, Law.moment] using h j hj
  | cons u us ih =>
    have ht : ∀ a ∈ us, 0 ≤ a ∧ a ≤ H := fun a ha => hs a (by simp [ha])
    have hi := ih ht (j := j) (by simp only [List.length_cons] at hj; omega)
    have hi' := ih ht (j := j+1) (by simp only [List.length_cons] at hj; omega)
    obtain ⟨hu, hU⟩ := hs u (by simp)
    let F := fun (a : Law) (k : ℕ) => a.eval (fun x => Q us x * x ^ k)
    have he (a : Law) :
        a.eval (fun x => Q (u :: us) x * x ^ j) = u * F a j - F a (j+1) := by
      simpa only [F, Q, pow_succ, mul_assoc] using
        eval_step a u (fun x => Q us x * x ^ j)
    rw [he, he]
    calc
      _ = |u * (F μ j - F ν j) - (F μ (j+1) - F ν (j+1))| := by congr 1; ring
      _ ≤ |u * (F μ j - F ν j)| + |F μ (j+1) - F ν (j+1)| := abs_sub _ _
      _ ≤ H * ((H + 1) ^ us.length * η) + (H + 1) ^ us.length * η := by
            rw [abs_mul, abs_of_nonneg hu]
            exact add_le_add (mul_le_mul hU hi (abs_nonneg _) hH) hi'
      _ = (H + 1) ^ (u :: us).length * η := by rw [List.length_cons, pow_succ]; ring

/-- The same estimate with a common degree bound M in the constant. -/
theorem polynomial_test (μ ν : Law) {H η : ℝ} {M : ℕ} (hH : 0 ≤ H) (hη : 0 ≤ η)
    (h : ∀ j : ℕ, j ≤ M → |μ.moment j - ν.moment j| ≤ η)
    {s : List ℝ} (hs : ∀ u ∈ s, 0 ≤ u ∧ u ≤ H) (hl : s.length ≤ M) :
    |μ.eval (Q s) - ν.eval (Q s)| ≤ (H + 1) ^ M * η := by
  have ht := moment_test μ ν hH h hs (j := 0) (by simpa using hl)
  simp only [pow_zero, mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hl) hη)

/-- Constants depend only on the size, interval, isolation and mass bounds. -/
def Cpos (K : ℕ) (H δ w₀ : ℝ) : ℝ :=
  (H + 1) ^ (2*K - 1) / (w₀ * (min 1 δ) ^ (2*K - 1))

def Cmin (K : ℕ) (H δ w₀ : ℝ) : ℝ :=
  Cpos K H δ w₀ + ((H + 1) ^ (2*K - 1) +
    (H + 1) ^ (2*K - 1) * Cpos K H δ w₀) / (min 1 δ) ^ (2*K - 1)

private theorem ordered_minimum {μ ν : Law} {K : ℕ} {H δ w₀ η : ℝ}
    (hm : Valid μ K H δ w₀) (hn : Valid ν K H δ w₀)
    (hd : 0 < δ) (hw : 0 < w₀) (hη : 0 ≤ η) (ho : μ.t ≤ ν.t)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 2*K - 1 → |μ.moment j - ν.moment j| ≤ η) :
    |μ.t - ν.t| + |μ.w - ν.w| ≤ Cmin K H δ w₀ * η := by
  let M := 2*K - 1
  let B := (H+1)^M
  let R := (min 1 δ)^M
  let s := μ.tail ++ ν.tail
  have hH := hm.t_lo.trans hm.t_hi
  have hR : 0 < R := pow_pos (lt_min zero_lt_one hd) _
  have hall : ∀ j : ℕ, j ≤ M → |μ.moment j - ν.moment j| ≤ η := by
    intro j hj
    cases j with
    | zero => simpa [Law.moment, hm.total, hn.total] using hη
    | succ k => exact h _ (Nat.succ_pos _) hj
  have hs : ∀ u ∈ s, μ.t + δ ≤ u ∧ u ≤ H := by
    intro u hu
    rcases List.mem_append.mp hu with ha | ha
    · exact ⟨hm.tail_lo u ha, hm.tail_hi u ha⟩
    · exact ⟨(add_le_add_right ho δ).trans (hn.tail_lo u ha), hn.tail_hi u ha⟩
  have hbox : ∀ u ∈ s, 0 ≤ u ∧ u ≤ H := by
    intro u hu
    exact ⟨(add_nonneg hm.t_lo hd.le).trans (hs u hu).1, (hs u hu).2⟩
  have hsize : s.length + 1 ≤ M := by
    simp only [s, List.length_append, M]
    have hmK := hm.size
    have hnK := hn.size
    omega
  have hlen : s.length ≤ M := by omega
  have hq : R ≤ Q s μ.t :=
    (pow_le_pow_of_le_one (lt_min zero_lt_one hd).le (min_le_left _ _) hlen).trans
      (Q_lower hd (fun u hu => (hs u hu).1))
  have hqm := hR.le.trans hq
  have hlip : |Q s μ.t - Q s ν.t| ≤ B * |μ.t - ν.t| :=
    (Q_lipschitz hm.t_lo hm.t_hi hn.t_lo hn.t_hi hbox).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hlen) (abs_nonneg _))
  have inclμ : ∀ x ∈ μ.tail, x ∈ s := fun _ hx => List.mem_append.mpr (Or.inl hx)
  have inclν : ∀ x ∈ ν.tail, x ∈ s := fun _ hx => List.mem_append.mpr (Or.inr hx)
  -- Adjoining the second minimum kills the entire second law, even if it
  -- already belongs to the first law's nonminimal support.
  have hloc : |μ.t - ν.t| ≤ Cpos K H δ w₀ * η := by
    have hx : ∀ u ∈ ν.t :: s, 0 ≤ u ∧ u ≤ H := by
      intro u hu
      rcases List.mem_cons.mp hu with he | he
      · subst u; exact ⟨hn.t_lo, hn.t_hi⟩
      · exact hbox u he
    have hi := polynomial_test μ ν hH hη hall hx (by simpa using hsize)
    rw [eval_Q μ (fun x hx' => List.mem_cons_of_mem _ (inclμ x hx')),
        eval_Q ν (fun x hx' => List.mem_cons_of_mem _ (inclν x hx')),
        Q_zero (List.mem_cons_self ..), mul_zero, sub_zero, Q, abs_mul,
        abs_of_nonneg (hw.le.trans hm.w_lo), abs_mul, abs_of_nonneg hqm,
        abs_sub_comm ν.t μ.t] at hi
    change |μ.t - ν.t| ≤ B / (w₀ * R) * η
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hw hR)]
    calc
      _ ≤ |μ.t - ν.t| * (μ.w * Q s μ.t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hm.w_lo hq hR.le (hw.le.trans hm.w_lo))
            (abs_nonneg _)
      _ = μ.w * (|μ.t - ν.t| * Q s μ.t) := by ring
      _ ≤ _ := hi
  have hmass : |μ.w - ν.w| ≤ (B + B * Cpos K H δ w₀) / R * η := by
    have hi := polynomial_test μ ν hH hη hall hbox hlen
    rw [eval_Q μ inclμ, eval_Q ν inclν] at hi
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    calc
      _ ≤ |μ.w - ν.w| * Q s μ.t := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ = |(μ.w * Q s μ.t - ν.w * Q s ν.t) - ν.w * (Q s μ.t - Q s ν.t)| := by
            rw [show μ.w * Q s μ.t - ν.w * Q s ν.t - ν.w * (Q s μ.t - Q s ν.t) =
                (μ.w - ν.w) * Q s μ.t by ring, abs_mul, abs_of_nonneg hqm]
      _ ≤ |μ.w * Q s μ.t - ν.w * Q s ν.t| + |ν.w * (Q s μ.t - Q s ν.t)| := abs_sub _ _
      _ ≤ B * η + 1 * (B * (Cpos K H δ w₀ * η)) := by
            rw [abs_mul, abs_of_nonneg (hw.le.trans hn.w_lo)]
            have hb : 0 ≤ B := pow_nonneg (by linarith) _
            exact add_le_add hi (mul_le_mul hn.w_hi
              (hlip.trans (mul_le_mul_of_nonneg_left hloc hb)) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  rw [Cmin, add_mul]
  exact add_le_add hloc hmass

/-- Stability for the minimum location and mass of two finite laws. -/
theorem isolated_minimum {μ ν : Law} {K : ℕ} {H δ w₀ η : ℝ}
    (hm : Valid μ K H δ w₀) (hn : Valid ν K H δ w₀)
    (hd : 0 < δ) (hw : 0 < w₀) (hη : 0 ≤ η)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 2*K - 1 → |μ.moment j - ν.moment j| ≤ η) :
    |μ.t - ν.t| + |μ.w - ν.w| ≤ Cmin K H δ w₀ * η := by
  rcases le_total μ.t ν.t with ho | ho
  · exact ordered_minimum hm hn hd hw hη ho h
  · rw [abs_sub_comm μ.t ν.t, abs_sub_comm μ.w ν.w]
    exact ordered_minimum hn hm hd hw hη ho fun j hj hk => by
      rw [abs_sub_comm]; exact h j hj hk

/-- Direct specialization to the moment range printed in the manuscript. -/
theorem lemma_min {μ ν : Law} {K : ℕ} {H δ w₀ η : ℝ}
    (hm : Valid μ K H δ w₀) (hn : Valid ν K H δ w₀)
    (hd : 0 < δ) (hw : 0 < w₀) (hη : 0 ≤ η)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 4*K - 3 → |μ.moment j - ν.moment j| ≤ η) :
    |μ.t - ν.t| + |μ.w - ν.w| ≤ Cmin K H δ w₀ * η := by
  exact isolated_minimum hm hn hd hw hη fun j hj hk => h j hj (by omega)

/-! ## Pair-support interpolation

The derivative data below are continuous on the closed interval and the
real derivatives are imposed only in the interior. This form also covers
a degenerate interval. The proof uses repeated Rolle on a strictly sorted
union of the supports. No lower bound on successive node gaps enters.
-/

open Set Polynomial

/-- A bounded jet of order M on [a,1], represented by consecutive derivatives. -/
structure Jet (F : ℕ → ℝ → ℝ) (M : ℕ) (a B : ℝ) : Prop where
  continuous : ∀ i ≤ M, ContinuousOn (F i) (Icc a 1)
  deriv : ∀ i < M, ∀ x ∈ Ioo a 1, HasDerivAt (F i) (F (i+1) x) x
  bound : ∀ i ≤ M, ∀ x ∈ Icc a 1, |F i x| ≤ B

/-- Between successive zeros there is a strictly ordered list of derivative zeros. -/
theorem rolle_step {a : ℝ} {f g : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a 1)) (hd : ∀ z ∈ Ioo a 1, HasDerivAt f (g z) z)
    {x : ℝ} {s : List ℝ} (hs : List.Pairwise (· < ·) (x :: s))
    (hx : ∀ z ∈ x :: s, z ∈ Icc a 1 ∧ f z = 0) :
    ∃ t : List ℝ, t.length = s.length ∧ List.Pairwise (· < ·) t ∧
      ∀ z ∈ t, x < z ∧ z ∈ Ioo a 1 ∧ g z = 0 := by
  induction s generalizing x with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons y ys ih =>
    obtain ⟨hxy, hy⟩ := List.pairwise_cons.mp hs
    obtain ⟨t, ht, hto, htz⟩ := ih hy (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    obtain ⟨hxx, hx0⟩ := hx x (by simp)
    obtain ⟨hyy, hy0⟩ := hx y (by simp)
    obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero (f' := g) (hxy y (by simp))
      (hc.mono (Icc_subset_Icc hxx.1 hyy.2)) (hx0.trans hy0.symm)
      (fun u hu => hd u (Ioo_subset_Ioo hxx.1 hyy.2 hu))
    refine ⟨z :: t, by simp [ht], List.pairwise_cons.mpr ⟨?_, hto⟩, ?_⟩
    · exact fun u hu => lt_trans hz.2 (htz u hu).1
    · intro u hu
      rcases List.mem_cons.mp hu with he | he
      · subst u
        exact ⟨hz.1, ⟨lt_of_le_of_lt hxx.1 hz.1, lt_of_lt_of_le hz.2 hyy.2⟩, hz0⟩
      · exact ⟨lt_trans (hxy y (by simp)) (htz u he).1, (htz u he).2⟩

theorem repeated_rolle {n : ℕ} {a : ℝ} {F : ℕ → ℝ → ℝ}
    (hc : ∀ i < n, ContinuousOn (F i) (Icc a 1))
    (hd : ∀ i < n, ∀ x ∈ Ioo a 1, HasDerivAt (F i) (F (i+1) x) x)
    {s : List ℝ} (hl : s.length = n+1) (hs : List.Pairwise (· < ·) s)
    (hz : ∀ z ∈ s, z ∈ Icc a 1 ∧ F 0 z = 0) :
    ∃ u ∈ Icc a 1, F n u = 0 := by
  induction n generalizing F s with
  | zero =>
    cases s with
    | nil => simp at hl
    | cons x xs => exact ⟨x, hz x (by simp)⟩
  | succ n ih =>
    cases s with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, ht, hto, htz⟩ := rolle_step (hc 0 (by omega)) (hd 0 (by omega)) hs hz
      rw [List.length_cons] at hl
      exact ih (F := fun i => F (i+1)) (fun i hi => hc (i+1) (by omega))
        (fun i hi => hd (i+1) (by omega)) (show t.length = n+1 by omega) hto
        (fun z hi => ⟨Ioo_subset_Icc_self (htz z hi).2.1, (htz z hi).2.2⟩)

private theorem top_derivative {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (x : ℝ) :
    (derivative^[n] p).eval x = (n.factorial : ℝ) * p.coeff n := by
  have hdeg : (derivative^[n] p).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative p n).trans
      (Nat.sub_eq_zero_of_le hp).le)
  rw [eq_C_of_natDegree_eq_zero hdeg, eval_C, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]

/-- A Newton correction has uniformly bounded top coefficient, regardless
of how tightly the nodes cluster. -/
theorem coefficient_bound {F : ℕ → ℝ → ℝ} {M n : ℕ} {a B : ℝ} (hf : Jet F M a B)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (hn : n ≤ M)
    {s : List ℝ} (hl : s.length = n+1) (hs : List.Pairwise (· < ·) s)
    (hz : ∀ z ∈ s, z ∈ Icc a 1 ∧ F 0 z = p.eval z) :
    |p.coeff n| ≤ B := by
  let G := fun (i : ℕ) (z : ℝ) => F i z - (derivative^[i] p).eval z
  have hc : ∀ i < n, ContinuousOn (G i) (Icc a 1) := by
    intro i hi
    exact (hf.continuous i (by omega)).sub (derivative^[i] p).differentiable.continuous.continuousOn
  have hd : ∀ i < n, ∀ z ∈ Ioo a 1, HasDerivAt (G i) (G (i+1) z) z := by
    intro i hi z hz'
    simp only [G, Function.iterate_succ_apply']
    exact (hf.deriv i (by omega) z hz').sub ((derivative^[i] p).hasDerivAt z)
  obtain ⟨z, hz', hzero⟩ := repeated_rolle hc hd hl hs
    (fun y hy => ⟨(hz y hy).1, sub_eq_zero.mpr (hz y hy).2⟩)
  have he : F n z = (n.factorial : ℝ) * p.coeff n :=
    (sub_eq_zero.mp hzero).trans (top_derivative hp z)
  have hb := hf.bound n hn z hz'
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hb
  have hfac : 1 ≤ (n.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  exact (le_mul_of_one_le_left (abs_nonneg _) hfac).trans hb

/-- Polynomial realization of the root factors Q. -/
def rootPoly : List ℝ → ℝ[X]
  | [] => 1
  | x :: xs => (C x - X) * rootPoly xs

theorem eval_rootPoly (s : List ℝ) (x : ℝ) : (rootPoly s).eval x = Q s x := by
  induction s with
  | nil => simp [rootPoly, Q]
  | cons u us ih => simp [rootPoly, Q, ih]

theorem degree_rootPoly (s : List ℝ) : (rootPoly s).natDegree ≤ s.length := by
  induction s with
  | nil => simp [rootPoly]
  | cons u us ih =>
    rw [rootPoly, List.length_cons]
    have h : (C u - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    exact natDegree_mul_le.trans ((add_le_add h ih).trans (by omega))

theorem top_rootPoly (s : List ℝ) : |(rootPoly s).coeff s.length| = 1 := by
  induction s with
  | nil => simp [rootPoly]
  | cons u us ih =>
    rw [rootPoly, sub_mul, List.length_cons, coeff_sub, coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (degree_rootPoly us)),
      mul_zero, zero_sub, abs_neg, ih]

theorem Q_ne {x : ℝ} {s : List ℝ} (hs : ∀ z ∈ s, x < z) : Q s x ≠ 0 := by
  induction s with
  | nil => simp [Q]
  | cons u us ih =>
    exact mul_ne_zero (sub_pos.mpr (hs u (by simp))).ne'
      (ih fun y hy => hs y (by simp [hy]))

private theorem weighted_add (s : List ℝ) (w f g : ℝ → ℝ) (c : ℝ) :
    weighted w (fun x => f x + c * g x) s = weighted w f s + c * weighted w g s := by
  induction s with
  | nil => simp [weighted]
  | cons u us ih => simp only [weighted, ih]; ring

theorem eval_add_mul (μ : Law) (f g : ℝ → ℝ) (c : ℝ) :
    μ.eval (fun x => f x + c * g x) = μ.eval f + c * μ.eval g := by
  unfold Law.eval
  rw [weighted_add]; ring

private theorem weighted_congr {s : List ℝ} (w : ℝ → ℝ) {f g : ℝ → ℝ}
    (h : ∀ x ∈ s, f x = g x) : weighted w f s = weighted w g s := by
  induction s with
  | nil => rfl
  | cons u us ih =>
    rw [weighted, weighted, h u (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem eval_congr (μ : Law) {f g : ℝ → ℝ}
    (h : ∀ x ∈ μ.t :: μ.tail, f x = g x) : μ.eval f = μ.eval g := by
  unfold Law.eval
  rw [h μ.t (by simp), weighted_congr μ.weight (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Newton interpolation with a simultaneous discrepancy estimate.
Each additional node requires only the previously proved root-polynomial test. -/
theorem newton_interpolation (μ ν : Law) {F : ℕ → ℝ → ℝ}
    {M : ℕ} {a B η : ℝ} (hf : Jet F M a B) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (h : ∀ j : ℕ, j ≤ M → |μ.moment j - ν.moment j| ≤ η)
    {s : List ℝ} (hs : List.Pairwise (· < ·) s)
    (hi : ∀ x ∈ s, x ∈ Icc a 1) (hl : s.length ≤ M+1) :
    ∃ p : ℝ[X], p.natDegree ≤ s.length - 1 ∧ p.coeff s.length = 0 ∧
      (∀ z ∈ s, F 0 z = p.eval z) ∧
      |μ.eval (fun z => p.eval z) - ν.eval (fun z => p.eval z)| ≤
        s.length * (B * ((1+1:ℝ)^M * η)) := by
  induction s with
  | nil =>
    have hz (ρ : Law) : ρ.eval (fun _ => 0) = 0 := by
      unfold Law.eval
      rw [weighted_zero _ _ (fun _ _ => rfl)]; simp
    exact ⟨0, by simp, by simp, by simp, by simp [hz]⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    have hix : ∀ z ∈ xs, z ∈ Icc a 1 := fun z hz => hi z (List.mem_cons_of_mem _ hz)
    rw [List.length_cons] at hl
    have hmx : xs.length ≤ M := by omega
    obtain ⟨p, hp, hpc, hpe, hpd⟩ := ih hxs hix (by omega)
    let c := (F 0 x - p.eval x) / Q xs x
    let r := p + C c * rootPoly xs
    have hr : r.natDegree ≤ xs.length :=
      (natDegree_add_le _ _).trans (max_le (hp.trans (Nat.sub_le _ _))
        ((natDegree_C_mul_le _ _).trans (degree_rootPoly xs)))
    have hrz (z : ℝ) : r.eval z = p.eval z + c * Q xs z := by
      simp only [r, eval_add, eval_mul, eval_C, eval_rootPoly]
    have hre : ∀ z ∈ x :: xs, F 0 z = r.eval z := by
      intro z hz
      rw [hrz]
      rcases List.mem_cons.mp hz with he | hz'
      · subst z
        rw [show c * Q xs x = F 0 x - p.eval x from div_mul_cancel₀ _ (Q_ne hx)]
        ring
      · rw [Q_zero hz', mul_zero, add_zero]; exact hpe z hz'
    have hc : |c| ≤ B := by
      have hb := coefficient_bound hf hr hmx (s := x :: xs) rfl hs
        (fun z hz => ⟨hi z hz, hre z hz⟩)
      simpa only [r, coeff_add, hpc, zero_add, coeff_C_mul, abs_mul,
        top_rootPoly, mul_one] using hb
    have hu : ∀ z ∈ xs, 0 ≤ z ∧ z ≤ 1 :=
      fun z hz => ⟨ha.trans (hix z hz).1, (hix z hz).2⟩
    have hq := polynomial_test μ ν zero_le_one hη h hu hmx
    refine ⟨r, by simpa using hr, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hr), hre, ?_⟩
    let L := fun (ρ : Law) => ρ.eval (fun z => p.eval z)
    have hev (ρ : Law) : ρ.eval (fun z => r.eval z) = L ρ + c * ρ.eval (Q xs) := by
      simp only [hrz, L, eval_add_mul]
    rw [hev, hev]
    calc
      _ = |(L μ - L ν) + c * (μ.eval (Q xs) - ν.eval (Q xs))| := by congr 1; ring
      _ ≤ |L μ - L ν| + |c * (μ.eval (Q xs) - ν.eval (Q xs))| := abs_add_le _ _
      _ ≤ xs.length * (B * ((1+1:ℝ)^M * η)) + B * ((1+1:ℝ)^M * η) := by
            rw [abs_mul]
            exact add_le_add hpd (mul_le_mul hc hq (abs_nonneg _) ((abs_nonneg _).trans hc))
      _ = _ := by rw [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Pair-support interpolation for arbitrary real atomic probabilities on [a,1].
The derivative jet bound B gives the uniform constant 2K B · 2^(2K−1). -/
theorem lemma_interp (μ ν : Law) {F : ℕ → ℝ → ℝ}
    {K : ℕ} {a B η : ℝ} (hf : Jet F (2*K-1) a B)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hm : μ.tail.length + 1 ≤ K) (hn : ν.tail.length + 1 ≤ K)
    (hmi : ∀ x ∈ μ.t :: μ.tail, x ∈ Icc a 1)
    (hni : ∀ x ∈ ν.t :: ν.tail, x ∈ Icc a 1)
    (he : μ.eval (fun _ => 1) = ν.eval (fun _ => 1))
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 2*K-1 → |μ.moment j - ν.moment j| ≤ η) :
    |μ.eval (F 0) - ν.eval (F 0)| ≤ ((2*K : ℕ) : ℝ) * B * 2^(2*K-1) * η := by
  let u := (μ.t :: μ.tail) ++ (ν.t :: ν.tail)
  let s := u.toFinset.sort (· ≤ ·)
  have mem (x : ℝ) : x ∈ s ↔ x ∈ μ.t :: μ.tail ∨ x ∈ ν.t :: ν.tail := by
    simp only [s, Finset.mem_sort, List.mem_toFinset, u, List.mem_append]
  have hi : ∀ x ∈ s, x ∈ Icc a 1 := fun x hx => ((mem x).mp hx).elim (hmi x) (hni x)
  have hl : s.length ≤ 2*K := by
    rw [show s.length = u.toFinset.card from Finset.length_sort _]
    exact u.toFinset_card_le.trans (by simp only [u, List.length_append, List.length_cons]; omega)
  have hall : ∀ j : ℕ, j ≤ 2*K-1 → |μ.moment j - ν.moment j| ≤ η := by
    intro j hj
    cases j with
    | zero => simpa [Law.moment, he] using hη
    | succ k => exact h _ (Nat.succ_pos _) hj
  obtain ⟨p, _, _, hp, hb⟩ := newton_interpolation μ ν hf ha hη hall
    (s := s) u.toFinset.sort_sorted_lt hi (by omega)
  rw [eval_congr μ (g := fun z => p.eval z) (fun z hz => hp z ((mem z).mpr (Or.inl hz))),
      eval_congr ν (g := fun z => p.eval z) (fun z hz => hp z ((mem z).mpr (Or.inr hz)))]
  refine hb.trans ?_
  calc
    _ ≤ ((2*K : ℕ) : ℝ) * (B * ((1+1:ℝ)^(2*K-1) * η)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
    _ = _ := by rw [one_add_one_eq_two]; ring


/-- A positive lower bound on the failure probabilities suffices to invert
the all-inactive mass, without differentiating a root at zero. -/
theorem failure_power_lower {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) (k : ℕ) :
    |x - y| * c^k ≤ |x^(k+1) - y^(k+1)| := by
  have aux (u v : ℝ) (hl : c ≤ v) (hu : v ≤ u) :
      |u-v| * c^k ≤ |u^(k+1)-v^(k+1)| := by
    have hv := hc.le.trans hl
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    calc
      (u - v) * c ^ k ≤ (u - v) * v ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hl _) (sub_nonneg.mpr hu)
      _ ≤ u^(k+1) - v^(k+1) := by
        rw [sub_mul, pow_succ', pow_succ']
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hv hu _) (hv.trans hu)) _
      _ ≤ _ := le_abs_self _
  rcases le_total y x with h | h
  · exact aux x y hy h
  · rw [abs_sub_comm, abs_sub_comm (x^(k+1))]; exact aux y x hx h

/-- Equation (eq:p) once the two isolated weights have been identified as
all-inactive masses. Here the source count is k+1. -/
theorem activation_bound {μ ν : Law} {K k : ℕ} {H δ w₀ η p p' c : ℝ}
    (hm : Valid μ K H δ w₀) (hn : Valid ν K H δ w₀)
    (hd : 0 < δ) (hw : 0 < w₀) (hη : 0 ≤ η)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 4*K - 3 → |μ.moment j - ν.moment j| ≤ η)
    (hc : 0 < c) (hp : c ≤ 1-p) (hp' : c ≤ 1-p')
    (he : μ.w = (1-p)^(k+1)) (he' : ν.w = (1-p')^(k+1)) :
    |p - p'| ≤ (Cmin K H δ w₀ / c^k) * η := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc _)]
  have ha := failure_power_lower hc hp hp' k
  rw [show 1-p-(1-p') = p'-p by ring, abs_sub_comm p' p, ← he, ← he'] at ha
  exact ha.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (lemma_min hm hn hd hw hη h))

end Calibration.Moments
