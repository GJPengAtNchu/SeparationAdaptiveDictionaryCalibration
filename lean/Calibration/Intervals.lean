import Calibration.Variance

/-!
# Pair-support interpolation on every compact subinterval of (0,1]

Lemma 3.1 allows an upper endpoint smaller than one. Rescale the support
by that endpoint and apply the one-normalized interpolation lemma. The
constant includes the largest amplification of a measured moment. The
singleton case follows from equality of total masses alone.
-/
noncomputable section
namespace Calibration.Intervals
open Set Moments

variable {a b : ℝ} {K : ℕ}

private def rescale (b : ℝ) (μ : Law) : Law :=
  ⟨μ.t / b, μ.w, μ.tail.map (fun x => x / b), fun y => μ.weight (y * b)⟩

private theorem rescale_eval (hb : 0 < b) (μ : Law) (f : ℝ → ℝ) :
    (rescale b μ).eval f = μ.eval (fun x => f (x / b)) := by
  have h (s : List ℝ) :
      weighted (fun y => μ.weight (y * b)) f (s.map (fun x => x / b)) =
        weighted μ.weight (fun x => f (x / b)) s := by
    induction s with
    | nil => rfl
    | cons u us ih => simp only [List.map_cons, weighted, div_mul_cancel₀ _ hb.ne', ih]
  simp only [rescale, Law.eval, h]

private theorem eval_mul (μ : Law) (f : ℝ → ℝ) (d : ℝ) :
    μ.eval (fun x => f x * d) = μ.eval f * d := by
  have h (s : List ℝ) : weighted μ.weight (fun x => f x * d) s =
      weighted μ.weight f s * d := by
    induction s with
    | nil => simp [weighted]
    | cons u us ih => rw [weighted, weighted, ih]; ring
  rw [Law.eval, Law.eval, h]
  ring

private theorem rescale_moment (hb : 0 < b) (μ : Law) (j : ℕ) :
    (rescale b μ).moment j = μ.moment j / b^j := by
  rw [Law.moment, rescale_eval hb, Law.moment]
  simp only [div_pow]
  simp only [div_eq_mul_inv]
  exact eval_mul μ _ _

private theorem rescale_support (hb : 0 < b) {μ : Law}
    (hi : ∀ x ∈ μ.t :: μ.tail, x ∈ Icc a b) :
    ∀ y ∈ (rescale b μ).t :: (rescale b μ).tail, y ∈ Icc (a/b) 1 := by
  intro y hy
  change y ∈ (μ.t :: μ.tail).map (fun x => x / b) at hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ⟨div_le_div_of_nonneg_right (hi x hx).1 hb.le, (div_le_one hb).mpr (hi x hx).2⟩

/-- Lemma 3.1 for finite atomic laws of equal total mass. The same
positive constant applies to every pair of supports and weights. -/
theorem pair_support {f : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hf : ContDiffOn ℝ (2*K-1 : ℕ) f (Icc a b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : Law, ∀ η : ℝ, 0 ≤ η →
      μ.tail.length + 1 ≤ K → ν.tail.length + 1 ≤ K →
      (∀ x ∈ μ.t :: μ.tail, x ∈ Icc a b) →
      (∀ x ∈ ν.t :: ν.tail, x ∈ Icc a b) →
      μ.eval (fun _ => 1) = ν.eval (fun _ => 1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 2*K-1 → |μ.moment j - ν.moment j| ≤ η) →
      |μ.eval f - ν.eval f| ≤ C * η := by
  have hpos := ha.trans_le hab
  rcases hab.eq_or_lt with he | hlt
  · subst b
    refine ⟨1,zero_lt_one,?_⟩
    intro μ ν η hη _ _ hi hi' hmass _
    have single (ρ : Law) (hh : ∀ x ∈ ρ.t :: ρ.tail, x ∈ Icc a a) :
        ρ.eval f = ρ.eval (fun _ => 1) * f a := by
      rw [← eval_mul]
      exact eval_congr ρ fun x hx => by rw [one_mul, le_antisymm (hh x hx).2 (hh x hx).1]
    rw [single μ hi, single ν hi', hmass, sub_self, abs_zero, one_mul]
    exact hη
  let g := fun t => f (t * b)
  have hg : ContDiffOn ℝ (2*K-1 : ℕ) g (Icc (a/b) 1) := by
    refine hf.comp (contDiffOn_id.mul contDiffOn_const) ?_
    intro t ht
    exact ⟨(div_le_iff₀ hpos).mp ht.1,
      (mul_le_mul_of_nonneg_right ht.2 hpos.le).trans_eq (one_mul b)⟩
  obtain ⟨C,hC,h⟩ := Variance.smooth_interp (by positivity : 0 ≤ a/b)
    ((div_lt_one hpos).mpr hlt) hg
  refine ⟨C / b^(2*K-1) + 1, by positivity, ?_⟩
  intro μ ν η hη hm hn hi hi' he ht
  have hmoment (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2*K-1) :
      |(rescale b μ).moment j - (rescale b ν).moment j| ≤ η / b^(2*K-1) := by
    rw [rescale_moment hpos, rescale_moment hpos, ← sub_div, abs_div,
      abs_of_pos (pow_pos hpos _)]
    exact div_le_div₀ hη (ht j hj hj') (by positivity) (pow_le_pow_of_le_one hpos.le hb hj')
  have hh := h (rescale b μ) (rescale b ν) (η / b^(2*K-1)) (by positivity)
    (by simpa [rescale] using hm) (by simpa [rescale] using hn)
    (rescale_support hpos hi) (rescale_support hpos hi')
    (by rw [rescale_eval hpos, rescale_eval hpos, he]) hmoment
  simp only [rescale_eval hpos, g, div_mul_cancel₀ _ hpos.ne'] at hh
  exact hh.trans (by rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]; linarith)

end Calibration.Intervals
