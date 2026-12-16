import Calibration.Features
import Calibration.Variance

/-!
# Cumulants of the conditional variance

We can work directly with the discrete variance law: differentiating its
MGF identity M' = K' M gives the triangular moment-to-cumulant recursion.
This avoids passing through the projected observation's higher even moments.
All derivatives are at zero unless a parameter t is displayed.
-/

noncomputable section
namespace Calibration.Recurrence
open Calibration.Moments Calibration.Variance Calibration.Cumulants Set

/-- The two branches in Leibniz's rule. No binomial coefficients are needed. -/
def prodJet (F G : ℕ → ℝ) (i j : ℕ) : ℕ → ℝ
  | 0 => F i * G j
  | n+1 => prodJet F G (i+1) j n + prodJet F G i (j+1) n

/-- All terms except the one in which every derivative acts on the first factor. -/
def lower (F G : ℕ → ℝ) (i j : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => lower F G (i+1) j n + prodJet F G i (j+1) n

theorem split_prod (F G : ℕ → ℝ) (i j n : ℕ) :
    prodJet F G i j n = F (i+n) * G j + lower F G i j n := by
  induction n generalizing i j with
  | zero => simp [prodJet, lower]
  | succ n ih =>
    rw [prodJet, lower, ih (i+1) j, show i+1+n = i+(n+1) by omega, add_assoc]

section Stability
variable {α : Type*} {d : α → α → ℝ → Prop} {f g : α → ℝ}

/-- Bounded functions with a uniform perturbation bound. The relation d
specifies the allowable feature discrepancy. -/
def Stable (d : α → α → ℝ → Prop) (f : α → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ (∀ x, |f x| ≤ B) ∧
    ∀ x y η, 0 ≤ η → d x y η → |f x - f y| ≤ B * η

theorem Stable.add (h : Stable d f) (k : Stable d g) :
    Stable d (fun x => f x + g x) := by
  obtain ⟨B, hb, hu, he⟩ := h
  obtain ⟨C, hc, hv, hd⟩ := k
  refine ⟨B+C, add_nonneg hb hc, fun x => (abs_add_le _ _).trans (add_le_add (hu x) (hv x)), ?_⟩
  intro x y η hη hxy
  rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (he _ _ _ hη hxy) (hd _ _ _ hη hxy))

theorem Stable.sub (h : Stable d f) (k : Stable d g) :
    Stable d (fun x => f x - g x) := by
  obtain ⟨B, hb, hu, he⟩ := h
  obtain ⟨C, hc, hv, hd⟩ := k
  refine ⟨B+C, add_nonneg hb hc, fun x => (abs_sub _ _).trans (add_le_add (hu x) (hv x)), ?_⟩
  intro x y η hη hxy
  rw [show f x - g x - (f y - g y) = (f x - f y) - (g x - g y) by ring, add_mul]
  exact (abs_sub _ _).trans (add_le_add (he _ _ _ hη hxy) (hd _ _ _ hη hxy))

theorem Stable.mul (h : Stable d f) (k : Stable d g) :
    Stable d (fun x => f x * g x) := by
  obtain ⟨B, hb, hu, he⟩ := h
  obtain ⟨C, hc, hv, hd⟩ := k
  refine ⟨B*C+B*C, by positivity, ?_, ?_⟩
  · intro x
    rw [abs_mul]
    exact (mul_le_mul (hu x) (hv x) (abs_nonneg _) hb).trans
      (le_add_of_nonneg_right (mul_nonneg hb hc))
  · intro x y η hη hxy
    calc
      _ = |f x * (g x - g y) + (f x - f y) * g y| := by congr 1; ring
      _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
      _ ≤ B * (C*η) + (B*η)*C := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hu x) (hd _ _ _ hη hxy) (abs_nonneg _) hb)
          (mul_le_mul (he _ _ _ hη hxy) (hv y) (abs_nonneg _) (mul_nonneg hb hη))
      _ = _ := by ring

variable {F G : α → ℕ → ℝ}

private theorem stable_prod (hg : ∀ n, Stable d (fun x => G x n)) (i j n : ℕ)
    (hf : ∀ r ≤ i+n, Stable d (fun x => F x r)) :
    Stable d (fun x => prodJet (F x) (G x) i j n) := by
  induction n generalizing i j with
  | zero => exact (hf i le_rfl).mul (hg j)
  | succ n ih =>
    simp only [prodJet]
    exact (ih (i+1) j fun r hr => hf r (by omega)).add
      (ih i (j+1) fun r hr => hf r (by omega))

private theorem stable_lower (hg : ∀ n, Stable d (fun x => G x n)) (i j n : ℕ)
    (hf : ∀ r < i+n, Stable d (fun x => F x r)) :
    Stable d (fun x => lower (F x) (G x) i j n) := by
  induction n generalizing i j with
  | zero => exact ⟨0, le_rfl, by simp [lower]⟩
  | succ n ih =>
    simp only [lower]
    exact (ih (i+1) j (fun r hr => hf r (by omega))).add
      (stable_prod hg i (j+1) n (fun r hr => hf r (by omega)))

/-- Uniformly stable moments give uniformly stable cumulants at each fixed order. -/
theorem stable_cumulants (hg : ∀ n, Stable d (fun x => G x n))
    (h0 : ∀ x, G x 0 = 1)
    (hrec : ∀ x n, G x (n+1) = prodJet (F x) (G x) 0 0 n) (n : ℕ) :
    Stable d (fun x => F x n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hlow := stable_lower (F := F) hg 0 0 n (fun r hr => ih r (by omega))
    have he : (fun x => F x n) =
        (fun x => G x (n+1) - lower (F x) (G x) 0 0 n) := by
      funext x
      rw [hrec, split_prod, h0, mul_one, zero_add, add_sub_cancel_right]
    rw [he]
    exact (hg (n+1)).sub hlow
end Stability

section Derivatives

/-- The derivative of a Leibniz expansion is the next expansion. -/
private theorem prod_deriv (F G : ℕ → ℝ → ℝ)
    (hf : ∀ i t, HasDerivAt (F i) (F (i+1) t) t)
    (hg : ∀ j t, HasDerivAt (G j) (G (j+1) t) t) (i j n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => prodJet (fun k => F k u) (fun k => G k u) i j n)
      (prodJet (fun k => F k t) (fun k => G k t) i j (n+1)) t := by
  induction n generalizing i j with
  | zero => simpa only [prodJet] using (hf i t).mul (hg j t)
  | succ n ih =>
    rw [prodJet]
    exact (ih (i+1) j).add (ih i (j+1))

def M (μ : Law) (i : ℕ) (t : ℝ) := μ.eval (fun x => x^i * Real.exp (x*t))

theorem M_deriv (μ : Law) (i : ℕ) (t : ℝ) :
    HasDerivAt (M μ i) (M μ (i+1) t) t := by
  have aux (x : ℝ) :
      HasDerivAt (fun t : ℝ => x^i * Real.exp (x*t)) (x^(i+1) * Real.exp (x*t)) t := by
    have ht := (((hasDerivAt_id' t).const_mul x).exp.const_mul (x^i))
    convert ht using 1
    rw [pow_succ]; ring
  have hw (s : List ℝ) :
      HasDerivAt (fun t : ℝ => weighted μ.weight (fun x => x^i * Real.exp (x*t)) s)
        (weighted μ.weight (fun x => x^(i+1) * Real.exp (x*t)) s) t := by
    induction s with
    | nil => exact hasDerivAt_const t (0:ℝ)
    | cons u us ih => exact ((aux u).const_mul (μ.weight u)).add ih
  exact ((aux μ.t).const_mul μ.w).add (hw μ.tail)

theorem M_zero (μ : Law) (i : ℕ) : M μ i 0 = μ.moment i := by
  simp only [M, mul_zero, Real.exp_zero, mul_one, Law.moment]

/-- A smooth log-MGF K determines the recurrence with F i = K^(i+1)(0). -/
theorem mgf_recurrence (μ : Law) (K : ℝ → ℝ) (hs : ∀ k : ℕ, ContDiff ℝ k K)
    (he : ∀ t, M μ 0 t = Real.exp (K t)) (n : ℕ) :
    μ.moment (n+1) = prodJet (fun i => iteratedDeriv (i+1) K 0) μ.moment 0 0 n := by
  let F := fun i : ℕ => iteratedDeriv (i+1) K
  have hf (i : ℕ) (t : ℝ) : HasDerivAt (F i) (F (i+1) t) t := by
    have ht := (hs (i+2)).differentiable_iteratedDeriv (i+1)
      (Nat.cast_lt.mpr (by omega))
    unfold F
    rw [iteratedDeriv_succ (n := i+1)]
    exact (ht t).hasDerivAt
  have hbase (t : ℝ) : M μ 1 t = F 0 t * M μ 0 t := by
    have hK : HasDerivAt K (F 0 t) t := by
      have hh := (hs 1).differentiable (by simp)
      simpa [F, iteratedDeriv_succ] using (hh t).hasDerivAt
    have hd := M_deriv μ 0 t
    rw [show M μ 0 = fun u => Real.exp (K u) from funext he] at hd
    rw [he, mul_comm]
    exact hd.unique hK.exp
  have alln (r : ℕ) (t : ℝ) :
      M μ (r+1) t = prodJet (fun k => F k t) (fun k => M μ k t) 0 0 r := by
    induction r generalizing t with
    | zero => exact hbase t
    | succ r ih =>
      have hd := M_deriv μ (r+1) t
      rw [show M μ (r+1) = fun u =>
        prodJet (fun k => F k u) (fun k => M μ k u) 0 0 r from funext ih] at hd
      exact hd.unique (prod_deriv F (M μ) hf (M_deriv μ) 0 0 r t)
  simpa only [M_zero, F] using alln n 0

end Derivatives

open Calibration.Features
open scoped NNReal

variable {m : ℕ}

/-- Log-MGF of the projected conditional variance. -/
def K (p : ℝ) (d : ℝ≥0) (a : Fin m → ℝ≥0) (t : ℝ) :=
  (d:ℝ) * t + ∑ i, psi p ((a i:ℝ) * t)

theorem K_identity {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (d : ℝ≥0) (a : Fin m → ℝ≥0) (t : ℝ) :
    M (atoms p d a) 0 t = Real.exp (K p d a t) := by
  have he : M (atoms p d a) 0 t = laplace p d a (-t) := by
    rw [M, atom_eval, laplace]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [value, mul_comm]
  rw [he, laplace_factorization, K, Real.exp_add, Real.exp_sum, neg_neg]
  rw [mul_comm t (d:ℝ)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold psi
  rw [Real.exp_log (add_pos (sub_pos.mpr hp.2) (mul_pos hp.1 (Real.exp_pos _))),
      mul_comm t, add_comm]

private theorem psi_smooth {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) : ContDiff ℝ n (psi p) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id.exp)).log
    fun _ => (add_pos (sub_pos.mpr hp.2) (mul_pos hp.1 (Real.exp_pos _))).ne'

theorem K_smooth {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (d : ℝ≥0) (a : Fin m → ℝ≥0) (n : ℕ) : ContDiff ℝ n (K p d a) := by
  unfold K
  exact (contDiff_const.mul contDiff_id).add (ContDiff.sum fun i _ =>
    (psi_smooth hp n).comp (contDiff_const.mul contDiff_id))

theorem K_derivative {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (d : ℝ≥0) (a : Fin m → ℝ≥0) {k : ℕ} (hk : 2 ≤ k) :
    iteratedDeriv k (K p d a) 0 =
      (κ k).eval p * ∑ i, (a i : ℝ)^k := by
  have h : ∀ i ∈ Finset.univ, ContDiff ℝ k (fun t => psi p ((a i:ℝ)*t)) :=
    fun i _ => (psi_smooth hp k).comp (contDiff_const.mul contDiff_id)
  have hd : ContDiff ℝ k (fun t : ℝ => (d:ℝ)*t) := contDiff_const.mul contDiff_id
  have hz : iteratedDeriv k (fun t : ℝ => (d:ℝ)*t) 0 = 0 := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r+2 := ⟨k-2, by omega⟩
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have he : deriv (fun t : ℝ => (d:ℝ)*t) = fun _ => (d:ℝ) := by
      funext x; simpa using ((hasDerivAt_id' x).const_mul (d:ℝ)).deriv
    rw [he, deriv_const']
    clear hk h hd; induction r with
    | zero => rfl
    | succ r ih => rw [iteratedDeriv_succ', deriv_const']; exact ih
  have hc : iteratedDeriv k (psi p) 0 = (κ k).eval p := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r+1 := ⟨k-1, by omega⟩
    exact cumulant_at_zero hp _
  have hs : ContDiff ℝ k (fun t => ∑ i, psi p ((a i:ℝ)*t)) := ContDiff.sum h
  change iteratedDeriv k ((fun t : ℝ => (d:ℝ)*t) +
    (fun t => ∑ i, psi p ((a i:ℝ)*t))) 0 = _
  rw [iteratedDeriv_add hd.contDiffAt hs.contDiffAt, hz, zero_add,
      iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_sum h, Finset.sum_apply,
      ContinuousMultilinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change iteratedDeriv k (fun t => psi p ((a i:ℝ)*t)) 0 = _
  rw [iteratedDeriv_comp_const_mul (psi_smooth hp k)]
  simp [hc, mul_comm]

structure Direction (m : ℕ) (H : ℝ) where
  p : ℝ
  d : ℝ≥0
  a : Fin m → ℝ≥0
  prob : p ∈ Ioo (0:ℝ) 1
  total : (d:ℝ) + ∑ i, (a i : ℝ) ≤ H

variable {H : ℝ}

def law (x : Direction m H) := atoms x.p x.d x.a
def relation (c : ℝ) (x y : Direction m H) (η : ℝ) := Close (law x) (law y) (2^m) c η
def moments (x : Direction m H) := (law x).moment
def sums (x : Direction m H) (k : ℕ) := ∑ i, (x.a i : ℝ)^k
def cums (x : Direction m H) (i : ℕ) := iteratedDeriv (i+1) (K x.p x.d x.a) 0

theorem law_bounded (x : Direction m H) : Bounded (law x) (2^m) H := by
  have h := atom_valid x.prob.1.le x.prob.2.le x.d x.a
    (le_refl _) x.total (fun i => (x.a i).coe_nonneg)
  refine ⟨h.size, ?_, h.total⟩
  intro u hu
  rcases List.mem_cons.mp hu with he | he
  · subst u; exact ⟨h.t_lo, h.t_hi⟩
  · exact ⟨(add_nonneg h.t_lo le_rfl).trans (h.tail_lo u he), h.tail_hi u he⟩

theorem stable_moments {c : ℝ} (hc : 0 < c) (hH : 0 < H) (k : ℕ) :
    Stable (relation c) (fun x : Direction m H => moments x k) := by
  obtain ⟨D, _, hd⟩ := moment_lift hc hH (2^m) k
  refine ⟨max (H^k) D, (pow_nonneg hH.le _).trans (le_max_left _ _), ?_, ?_⟩
  · intro x
    refine le_trans ?_ (le_max_left _ _)
    change |moments x k| ≤ H ^ k
    rw [moments, Law.moment, law, atom_eval]
    have hval (s : Finset (Fin m)) : value x.d x.a s ≤ H := by
      simp only [value, variance, NNReal.coe_add, NNReal.coe_sum]
      exact (add_le_add le_rfl (Finset.sum_le_univ_sum_of_nonneg
        (fun i => (x.a i).coe_nonneg))).trans x.total
    have hw (s : Finset (Fin m)) := weight_nonneg x.prob.1.le x.prob.2.le s
    have hv (s : Finset (Fin m)) : 0 ≤ value x.d x.a s := (variance x.d x.a s).coe_nonneg
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hv i) _))]
    calc
      _ ≤ ∑ s : Finset (Fin m), weight x.p s * H^k := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv s) (hval s) k) (hw s)
      _ = _ := by rw [← Finset.sum_mul, weight_sum, one_mul]
  · intro x y η hη he
    exact (hd _ _ (law_bounded x) (law_bounded y) _ hη he).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hη)

theorem stable_cums {c : ℝ} (hc : 0 < c) (hH : 0 < H) (n : ℕ) :
    Stable (relation c) (fun x : Direction m H => cums x n) := by
  refine stable_cumulants (G := moments) (F := cums) (stable_moments hc hH) ?_ ?_ n
  · intro x; simp [moments, Law.moment, law, atom_total]
  · intro x j
    exact mgf_recurrence (law x) (K x.p x.d x.a)
      (K_smooth x.prob x.d x.a) (K_identity x.prob x.d x.a) j

theorem scaled_discrepancy {c : ℝ} (hc : 0 < c) (hH : 0 < H) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Direction m H, ∀ η, 0 ≤ η → relation c x y η →
      ∀ k, 2 ≤ k → k ≤ N → |A k x.p * sums x k - A k y.p * sums y k| ≤ C * η := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ => by omega⟩
  | succ N ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, hD, _, hd⟩ := stable_cums (m := m) hc hH N
    let T : ℝ := (2*(N+1)-1).doubleFactorial
    refine ⟨max C (T * D), hC.trans (le_max_left _ _), ?_⟩
    intro x y η hη hr k hk hk'
    by_cases he : k = N+1
    · subst k
      have hK (u : Direction m H) : A (N+1) u.p * sums u (N+1) = T * cums u N := by
        rw [A, cums, K_derivative u.prob u.d u.a hk, mul_assoc]; rfl
      rw [hK, hK, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ T from Nat.cast_nonneg _)]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hη)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hd x y η hη hr) (Nat.cast_nonneg _)
    · exact (h x y η hη hr k hk (by omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hη)

theorem sum_bound {N k : ℕ} (x : Direction m H) (hk : k ≤ N) :
    |sums x k| ≤ (m:ℝ) * (max 1 H)^N := by
  unfold sums
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (x.a i).coe_nonneg _)]
  calc
    _ ≤ ∑ _i : Fin m, (max 1 H)^N := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (x.a i:ℝ) ≤ H :=
        (Finset.single_le_sum (fun j _ => (x.a j).coe_nonneg) (Finset.mem_univ i)).trans
          ((le_add_of_nonneg_left x.d.coe_nonneg).trans x.total)
      exact (pow_le_pow_left₀ (x.a i).coe_nonneg (hi.trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hk)
    _ = _ := by simp

/-- An end-to-end scalar reduction. The informative projected lists need
only have a common positive floor. Every selected exponent belongs to
{2j, 2j+1} with 1 ≤ j ≤ m. The bound is uniform over both dictionaries. -/
theorem selected_moments {P : Set ℝ} (hP : IsCompact P) (hne : P.Nonempty)
    (hp : P ⊆ Ioo (0:ℝ) 1) {c H δ b : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hδ : 0 < δ) (hb : 0 < b) (m : ℕ) (hm : 0 < m) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (p p' : ℝ) (d d' : ℝ≥0) (a a' : Fin m → ℝ≥0),
      p ∈ P → p' ∈ P → b ≤ 1-p → b ≤ 1-p' →
      (d : ℝ) + ∑ i, (a i : ℝ) ≤ H → (d' : ℝ) + ∑ i, (a' i : ℝ) ≤ H →
      (∀ i, δ ≤ a i) → (∀ i, δ ≤ a' i) →
      ∀ η : ℝ, 0 ≤ η →
      Close (atoms p d a) (atoms p' d' a') (2^m) c η →
      ∃ k : Fin m → ℕ, (∀ j, 0 < k j) ∧ (∀ j, k j ≤ 2*m+1) ∧ Function.Injective k ∧
        (∀ r, |(∑ j, (a j : ℝ) ^ k r) - (∑ j, (a' j : ℝ) ^ k r)| ≤ E * η) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  obtain ⟨D, hD, hd⟩ := activation_from_radial hc hH hδ (pow_pos hb (n+1))
    hb (2^(n+1)) n
  obtain ⟨C, hC, h⟩ := scaled_discrepancy (m := n+1) hc hH (2*(n+1)+1)
  have hB : 0 ≤ ((n+1:ℕ):ℝ) * (max 1 H)^(2*(n+1)+1) := by positivity
  obtain ⟨E, hE, he⟩ := selected_bound hP hne hp (n+1) hB hC hD
  refine ⟨E, hE, ?_⟩
  intro p p' d d' a a' hpt hpt' hb1 hb2 ht ht' ha ha' η hη hclose
  let x : Direction (n+1) H := ⟨p,d,a,hp hpt,ht⟩
  let y : Direction (n+1) H := ⟨p',d',a',hp hpt',ht'⟩
  have hμ := atom_valid (hp hpt).1.le (hp hpt).2.le d a
    (pow_le_pow_left₀ hb.le hb1 (n+1)) ht ha
  have hν := atom_valid (hp hpt').1.le (hp hpt').2.le d' a'
    (pow_le_pow_left₀ hb.le hb2 (n+1)) ht' ha'
  have hpq : |p'-p| ≤ D * η := by
    rw [abs_sub_comm]
    exact hd _ _ hμ hν _ _ _ hb1 hb2 rfl rfl hη hclose
  have hfinal := he p hpt p' hpt' η (sums x) (sums y) hpq
    (fun _ _ hk => sum_bound y hk) (h x y η hη hclose)
  refine ⟨fun i => chooseOrder (i.val+1) p, ?_, ?_, ?_, ?_⟩
  · intro j
    exact lt_of_lt_of_le (by norm_num : 0 < (2:ℕ))
      (choice_bounds (j := j.val+1) (m := n+1) (by omega) (by omega) p).1
  · intro j
    have hupper := (choice_bounds (j := j.val+1) (m := n+1) (by omega) (by omega) p).2
    change chooseOrder (j.val+1) p ≤ 2*(n+1)+1
    omega
  · intro i j hij
    apply Fin.ext
    exact Nat.succ.inj ((choice_strictMono p).injective hij)
  · intro r
    exact hfinal (r.val+1) (by omega) (by omega)

end Calibration.Recurrence
