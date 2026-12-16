import Calibration.BothBanks
import Calibration.PairBound

/-!
# A common scale for features, total variation and both Pearson divergences

All conclusions here concern the original observation laws. The whitening
map is used only to prove them. The two comparisons are expressed as closed
intervals or inequalities with explicit constants.
-/
noncomputable section
namespace Calibration.Divergence
open MeasureTheory Set Directions Independent Upper Targets Information Testing
open Cancellation Likelihood

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {k n : ℕ}
    {M : Model Θ Ω (k+1) n}

theorem probability (M : Model Θ Ω (k+1) n) (i : Θ) : IsProbabilityMeasure (M.law i) := by
  letI := M.probability i
  exact isProbabilityMeasure_map (signal_measurable (M.source i) (M.D i)).aemeasurable

attribute [local instance] probability

def delta (B : BothBanks.Bank M) (i j : Θ) :=
  dist (population M.law (cosine B.u) i) (population M.law (cosine B.u) j)

/-- The argument of the comparison in eq:sep-information. -/
def resolution (M : Model Θ Ω (k+1) n) (i j : Θ) :=
  scale (k+1) (dist (factorMultiset (M.D i)) (factorMultiset (M.D j)))
    (factorGap M.hm (M.D i))

/-- For scale r the features and twice TV have order r, and the two
divergences have order r². The likelihood conditions hold in both directions. -/
structure Sharp (B : BothBanks.Bank M) (i j : Θ) (l u r : ℝ) : Prop where
  forward_valid : PairBound.FinitePearson (M.law i) (M.law j)
  reverse_valid : PairBound.FinitePearson (M.law j) (M.law i)
  feature : delta B i j ∈ Icc (l*r) (u*r)
  variation : tv (M.law i) (M.law j) ∈ Icc (l*r/2) (u*r/2)
  forward : Pearson.div (M.law i) (M.law j) ∈ Icc (l^2*r^2) (u^2*r^2)
  reverse : Pearson.div (M.law j) (M.law i) ∈ Icc (l^2*r^2) (u^2*r^2)

def Joint (M : Model Θ Ω (k+1) n) (i j : Θ) (l u : ℝ) : Prop :=
  Pearson.div (M.law i) (M.law j) ∈ Icc (l * resolution M i j) (u * resolution M i j) ∧
  Pearson.div (M.law j) (M.law i) ∈ Icc (l * resolution M i j) (u * resolution M i j)

variable {i j : Θ} {f g : Vec n → ℝ} {l K r : ℝ}

theorem compare (B : BothBanks.Bank M) (hl : 0 < l) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hlow : l*r ≤ delta B i j) (e : Vec n ≃ᵐ Vec n)
    (hf : Density ((M.law i).map e) f) (hg : Density ((M.law j).map e) g)
    (hp : PearsonAtMost f g (K*r^2)) (hq : PearsonAtMost g f (K*r^2)) :
    Sharp B i j l (Real.sqrt K) r := by
  have hd : delta B i j ≤ 2 * tv (M.law i) (M.law j) :=
    feature_distance M.law (cosine B.u)
      (fun j => Real.continuous_cos.measurable.comp (B.hu j))
      (fun _ _ => Real.abs_cos_le_one _) i j
  have ht := tv_square e hf hg hp.1
  have ht' := tv_square e hg hf hq.1
  rw [tv_symm] at ht'
  have hb := hlow.trans hd
  have hu : 2 * tv (M.law i) (M.law j) ≤ Real.sqrt K * r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.sqrt K), Real.sq_sqrt hK]
    exact ht.trans hp.2
  have hlo := pow_le_pow_left₀ (mul_nonneg hl.le hr) hb 2
  rw [mul_pow] at hlo
  refine ⟨⟨Pearson.ac e hf hg hp.1,Pearson.square_integrable e hf hg hp.1⟩,
    ⟨Pearson.ac e hg hf hq.1,Pearson.square_integrable e hg hf hq.1⟩,
    ⟨hlow,hd.trans hu⟩,⟨by linarith,by linarith⟩,?_,?_⟩
  · rw [Pearson.eq e hf hg hp.1,Real.sq_sqrt hK]
    exact ⟨hlo.trans ht,hp.2⟩
  · rw [Pearson.eq e hg hf hq.1,Real.sq_sqrt hK]
    exact ⟨hlo.trans ht',hq.2⟩

/-- The constants below depend only on the geometry, the fixed bank and
the common envelope. They do not depend on either path parameter. -/
theorem rectangle (B : BothBanks.Bank M) {a c s η : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) (hK : 0 ≤ K)
    (hρ : c*s*|η| ≤ dist (factorMultiset (M.D i)) (factorMultiset (M.D j)))
    (hΔ : a*s ≤ factorGap M.hm (M.D i)) (e : Vec n ≃ᵐ Vec n)
    (hf : Density ((M.law i).map e) f) (hg : Density ((M.law j).map e) g)
    (hp : PearsonAtMost f g (K * η^2 * s^(2*(k+1))))
    (hq : PearsonAtMost g f (K * η^2 * s^(2*(k+1)))) :
    Sharp B i j (c*a^k/B.C) (Real.sqrt K) (|η| *s^(k+1)) ∧
    Joint M i j (1/B.C^2) (K/(c*a^k)^2) := by
  have hC := B.hC
  have hlin := hρ.trans (B.inv.linear i ((mul_pos ha hs).trans_le hΔ) j)
  simp only [Nat.add_sub_cancel,div_mul_eq_mul_div] at hlin
  rw [le_div_iff₀ (pow_pos ((mul_pos ha hs).trans_le hΔ) k)] at hlin
  have hl : c*a^k/B.C*(|η| *s^(k+1)) ≤ delta B i j := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC,mul_comm (delta B i j)]
    calc
      _ = c*s*|η| *(a*s)^k := by rw [pow_succ, mul_pow]; ring
      _ ≤ c*s*|η| *(factorGap M.hm (M.D i))^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ha hs).le hΔ _) (by positivity)
      _ ≤ _ := hlin
  constructor
  · have hscale : K * (|η| * s^(k+1))^2 = K * η^2 * s^(2*(k+1)) := by
      rw [mul_pow,sq_abs,Nat.mul_comm 2 (k+1),pow_mul,mul_assoc]
    exact compare B (by positivity) (by positivity) hK hl e hf hg
      (hscale.symm ▸ hp) (hscale.symm ▸ hq)
  · obtain ⟨hl₁,hl₂,hl₃,hu,_⟩ := separation_information M.law B.u B.hu
      B.inv (Nat.succ_pos k) hC hK ha hc hs i j hρ hΔ e hf hg hp hq
    have hl' := (hl₁.trans hl₂).trans hl₃
    unfold Joint resolution
    rw [Pearson.eq e hf hg hp.1,Pearson.eq e hg hf hq.1,one_div,inv_mul_eq_div]
    exact ⟨⟨hl'.trans (min_le_left _ _),(le_max_left _ _).trans hu⟩,
      ⟨hl'.trans (min_le_right _ _),(le_max_right _ _).trans hu⟩⟩

end Calibration.Divergence
