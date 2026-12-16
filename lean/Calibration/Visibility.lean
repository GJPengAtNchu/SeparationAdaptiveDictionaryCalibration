import Calibration.Hankel

/-! Section 7.2. At fixed dictionary and activation, equality of the measured
population features is equivalent to equality of the Hankel projections. -/

noncomputable section
namespace Calibration.Hankel
open MeasureTheory Set Directions Independent Features
open scoped NNReal RealInnerProductSpace

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {m n q : ℕ}

private theorem one_radius {p c : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hc : 0 < c)
    {d e : ℝ≥0} {a : Fin m → ℝ≥0}
    (h : Variance.feature c (atoms p d a) 1 = Variance.feature c (atoms p e a) 1) :
    d = e := by
  have hf (x : ℝ≥0) : Variance.feature c (atoms p x a) 1 = laplace p x a c := by
    rw [Variance.feature, atom_eval]
    simp only [laplace, value, Nat.cast_one, mul_one, neg_mul]
  rw [hf,hf,laplace_factorization,laplace_factorization] at h
  have hx : 0 < ∏ i, (p * Real.exp (-c * a i) + (1-p)) :=
    Finset.prod_pos fun i _ => add_pos (mul_pos hp.1 (Real.exp_pos _)) (sub_pos.mpr hp.2)
  have hr := Real.exp_injective (mul_right_cancel₀ hx.ne' h)
  exact NNReal.eq_iff.mpr (mul_left_cancel₀ (neg_ne_zero.mpr hc.ne') hr)

theorem projected_noise (M : Model Θ Ω m n) {θ u : Θ} (hD : M.D θ = M.D u)
    (hp : M.p θ = M.p u) {c : ℝ} (hc : 0 < c) {t : Fin q → ℝ}
    (h : AnyRow.bank M c t θ = AnyRow.bank M c t u) (r : Fin q) :
    M.noiseVar θ (unitRow n (t r)) = M.noiseVar u (unitRow n (t r)) := by
  have hl : 0 < (2:ℕ)^m := by positivity
  let i : Fin (2*2^m-1) := ⟨0, by omega⟩
  have he := congrFun h (r,i)
  rw [AnyRow.bank_eq M hc θ, AnyRow.bank_eq M hc u,hD,hp] at he
  exact one_radius (M.activation u) hc he

theorem measured_iff (M : Model Θ Ω m n) {θ u : Θ} (hD : M.D θ = M.D u)
    (hp : M.p θ = M.p u) {c : ℝ} (hc : 0 < c) {t : Fin (4*m*(n-1)+1) → ℝ}
    (ht : Function.Injective t) :
    AnyRow.bank M c t θ = AnyRow.bank M c t u ↔
      entries (M.cov θ) - entries (M.cov u) ∈ (space n)ᗮ := by
  refine ⟨fun h => ?_,fun he => rows_invisible M hD hp he hc t⟩
  have hm : 0 < m := by have := M.hm; omega
  have hn : 0 < n := by have := M.hn; omega
  rw [← measured_span hm hn ht, Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r,rfl⟩ := hy
    rw [inner_sub_right,pairing,pairing,sub_eq_zero]
    exact NNReal.eq_iff.mp (projected_noise M hD hp hc h r)
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul a x _ hx => rw [real_inner_smul_left,hx,mul_zero]

end Calibration.Hankel
