import Calibration.Cancellation

/-!
# The mixed density derivative in Section 5

A finite mixture of exponentials of log normalizers minus quadratic forms.
The inputs are scalar bounds on the scale jets and their parameter derivatives
and a lower bound on the quadratic forms. The calculus below supplies the
mixed-derivative envelope, including boundary points of the scale interval.
-/

noncomputable section
namespace Calibration.Envelope
open Set Finset

variable {ι : Type*} {b M : ℝ}

/-- Differentiate a product with bounded factors and bounded derivatives. -/
private theorem product (t : Finset ι) (f : ι → ℝ → ℝ) (hM : 1 ≤ M)
    (hf : ∀ i, DifferentiableAt ℝ (f i) b)
    (h0 : ∀ i, ‖f i b‖ ≤ M) (h1 : ∀ i, ‖deriv (f i) b‖ ≤ M) :
    DifferentiableAt ℝ (fun w => ∏ i ∈ t, f i w) b ∧
    ‖∏ i ∈ t, f i b‖ ≤ M ^ t.card ∧
    ‖deriv (fun w => ∏ i ∈ t, f i w) b‖ ≤ t.card * M ^ t.card := by
  classical
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [prod_insert hi, card_insert_of_not_mem hi]
    refine ⟨(hf i).mul ih.1, ?_, ?_⟩
    · rw [norm_mul, pow_succ']
      exact mul_le_mul (h0 i) ih.2.1 (norm_nonneg _) hM0
    rw [deriv_mul (hf i) ih.1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul (h1 i) ih.2.1 (norm_nonneg _) hM0)
      (mul_le_mul (h0 i) ih.2.2 (norm_nonneg _) hM0)).trans (by
        rw [pow_succ', Nat.cast_add, Nat.cast_one]
        exact le_of_eq (by ring))

private theorem exp_iter (m : ℕ) : iteratedDeriv m Real.exp = Real.exp := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (Real.hasDerivAt_exp x).deriv

/-- Uniform bounds on a sum and its derivative. -/
private theorem sums [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f i) b ∧ ‖deriv (f i) b‖ ≤ M) :
    DifferentiableAt ℝ (fun w => ∑ i, f i w) b ∧
    ‖deriv (fun w => ∑ i, f i w) b‖ ≤ Fintype.card ι * M := by
  have hd : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (f i) b := fun i _ => (hf i).1
  refine ⟨DifferentiableAt.sum hd, ?_⟩
  rw [deriv_sum hd]
  refine (norm_sum_le _ _).trans ?_
  simpa using (sum_le_sum (s := univ) (fun i _ => (hf i).2))

variable {m : ℕ} {s S : ℝ}

/-- A Faà di Bruno bound with explicit dependence on the number of partitions. -/
theorem exp_jet (q : ℝ → ℝ → ℝ) (hM : 1 ≤ M)
    (hq : ∀ w, ContDiffAt ℝ m (q w) s)
    (hd : ∀ j ≤ m, DifferentiableAt ℝ (fun w => iteratedDeriv j (q w) s) b)
    (hu : ∀ j ≤ m, ‖iteratedDeriv j (q b) s‖ ≤ M)
    (hv : ∀ j ≤ m, ‖deriv (fun w => iteratedDeriv j (q w) s) b‖ ≤ M) :
    DifferentiableAt ℝ (fun w => iteratedDeriv m (Real.exp ∘ q w) s) b ∧
    ‖deriv (fun w => iteratedDeriv m (Real.exp ∘ q w) s) b‖ ≤
      Fintype.card (OrderedFinpartition m) *
        (((m : ℝ) + 1) * M ^ (m + 1) * Real.exp (q b s)) := by
  let P (d : OrderedFinpartition m) (w : ℝ) :=
    ∏ i, iteratedDeriv (d.partSize i) (q w) s
  have heq : (fun w => iteratedDeriv m (Real.exp ∘ q w) s) =
      (fun w => ∑ d : OrderedFinpartition m, Real.exp (q w s) * P d w) := by
    funext w
    rw [iteratedDeriv_comp_eq_sum_orderedFinpartition Real.contDiff_exp.contDiffAt (hq w) le_rfl]
    simp only [exp_iter, P]
  rw [heq]
  refine sums (fun d w => Real.exp (q w s) * P d w) ?_
  intro d
  obtain ⟨hpd,hpu,hpv⟩ := product univ
    (fun (i : Fin d.length) w => iteratedDeriv (d.partSize i) (q w) s)
    hM (fun i => hd _ (d.partSize_le i)) (fun i => hu _ (d.partSize_le i))
    (fun i => hv _ (d.partSize_le i))
  simp only [card_univ, Fintype.card_fin] at hpu hpv
  have hqd : DifferentiableAt ℝ (fun w => q w s) b := by
    simpa using hd 0 (Nat.zero_le m)
  have hqv : ‖deriv (fun w => q w s) b‖ ≤ M := by
    simpa using hv 0 (Nat.zero_le m)
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hdp : DifferentiableAt ℝ (P d) b := hpd
  have hde := hqd.hasDerivAt.exp
  refine ⟨hde.differentiableAt.mul hdp, ?_⟩
  rw [deriv_mul hde.differentiableAt hdp, hde.deriv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have H₀ : ‖P d b‖ ≤ M ^ m := hpu.trans (pow_le_pow_right₀ hM d.length_le)
  have H₁ : ‖deriv (P d) b‖ ≤ m * M ^ (m+1) := hpv.trans
    (mul_le_mul (Nat.cast_le.mpr d.length_le)
      (pow_le_pow_right₀ hM (d.length_le.trans (Nat.le_succ m))) (by positivity) (by positivity))
  calc
    _ ≤ Real.exp (q b s) * M * M ^ m + Real.exp (q b s) * (m * M ^ (m+1)) := by
      gcongr
    _ = _ := by rw [pow_succ]; ring

variable [Fintype ι] {L r : ℝ}

/-- The constant in the spatial envelope, common to all scales, parameters
and spatial arguments for which the input bounds hold with the same L. -/
def constant (ι : Type*) [Fintype ι] (m : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ι * (Fintype.card (OrderedFinpartition m) *
    (((m : ℝ) + 1) * (L ^ (m + 1) * 2 ^ m) * Real.exp L))

theorem constant_nonneg (hL : 1 ≤ L) : 0 ≤ constant ι m L := by
  have : 0 ≤ L := zero_le_one.trans hL
  unfold constant
  positivity

/-- Take r equal to the norm of the spatial argument, a the log of the
weighted normalizer, and Q the half quadratic form. The two conclusions
have the form of DensityInput.hdiff and DensityInput.hbound with d=2(m+1). -/
theorem mixture (hS : 0 < S) (hs : s ∈ Icc 0 S) (hL : 1 ≤ L)
    (a Q : ι → ℝ → ℝ → ℝ)
    (ha : ∀ i w, ContDiffAt ℝ m (a i w) s)
    (hQ : ∀ i w, ContDiffAt ℝ m (Q i w) s)
    (haj : ∀ i j, j ≤ m →
      DifferentiableAt ℝ (fun w => iteratedDeriv j (a i w) s) b ∧
      ‖iteratedDeriv j (a i b) s‖ ≤ L ∧
      ‖deriv (fun w => iteratedDeriv j (a i w) s) b‖ ≤ L)
    (hQj : ∀ i j, j ≤ m →
      DifferentiableAt ℝ (fun w => iteratedDeriv j (Q i w) s) b ∧
      ‖iteratedDeriv j (Q i b) s‖ ≤ L * r ^ 2 ∧
      ‖deriv (fun w => iteratedDeriv j (Q i w) s) b‖ ≤ L * r ^ 2)
    (hfloor : ∀ i, 2 * r ^ 2 / 5 ≤ Q i b s) :
    let F := fun w => iteratedDerivWithin m
      (fun t => ∑ i, Real.exp (a i w t - Q i w t)) (Icc 0 S) s
    DifferentiableAt ℝ F b ∧
      ‖deriv F b‖ ≤ constant ι m L * (1 + r ^ (2 * (m+1))) * Real.exp (-2 * r ^ 2 / 5) := by
  let q := fun i w => a i w - Q i w
  let G := fun i w => iteratedDeriv m (Real.exp ∘ q i w) s
  have smooth : ∀ i w, ContDiffAt ℝ m (q i w) s :=
    fun i w => (ha i w).sub (hQ i w)
  have heq : (fun w => iteratedDerivWithin m
      (fun t => ∑ i, Real.exp (a i w t - Q i w t)) (Icc 0 S) s) =
      (fun w => ∑ i, G i w) := by
    funext w
    have hx : ∀ i, ContDiffAt ℝ m (Real.exp ∘ q i w) s :=
      fun i => (smooth i w).exp
    change iteratedDerivWithin m (fun t => ∑ i, (Real.exp ∘ q i w) t) (Icc 0 S) s = _
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_sum_apply (f := fun i => Real.exp ∘ q i w)
        (uniqueDiffOn_Icc hS) hs (fun i _ => (hx i).contDiffWithinAt),
      ContinuousMultilinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hS) (hx i) hs]
    rfl
  dsimp only
  rw [heq]
  unfold constant
  rw [mul_assoc (Fintype.card ι : ℝ), mul_assoc (Fintype.card ι : ℝ)]
  apply sums G
  intro i
  let M := L * (1 + r ^ 2)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hL (by nlinarith [sq_nonneg r])
  have jets (j : ℕ) (hj : j ≤ m) :
      DifferentiableAt ℝ (fun w => iteratedDeriv j (q i w) s) b ∧
      ‖iteratedDeriv j (q i b) s‖ ≤ M ∧
      ‖deriv (fun w => iteratedDeriv j (q i w) s) b‖ ≤ M := by
    obtain ⟨ha₁, ha₂, ha₃⟩ := haj i j hj
    obtain ⟨hQ₁, hQ₂, hQ₃⟩ := hQj i j hj
    have hj' : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast hj
    have eq (w : ℝ) : iteratedDeriv j (q i w) s =
        iteratedDeriv j (a i w) s - iteratedDeriv j (Q i w) s :=
      iteratedDeriv_sub ((ha i w).of_le hj') ((hQ i w).of_le hj')
    simp only [eq]
    refine ⟨ha₁.sub hQ₁, ?_, ?_⟩
    · exact (norm_sub_le _ _).trans ((add_le_add ha₂ hQ₂).trans (le_of_eq (by unfold M; ring)))
    rw [deriv_sub ha₁ hQ₁]
    exact (norm_sub_le _ _).trans ((add_le_add ha₃ hQ₃).trans (le_of_eq (by unfold M; ring)))
  obtain ⟨hd,hb⟩ := exp_jet (q i) hM (smooth i) (fun j hj => (jets j hj).1)
    (fun j hj => (jets j hj).2.1) (fun j hj => (jets j hj).2.2)
  refine ⟨hd, hb.trans ?_⟩
  have hu : M ^ (m + 1) ≤ L ^ (m + 1) * (2 ^ m * (1 + r ^ (2 * (m+1)))) := by
    unfold M
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_pow, ← pow_mul, Nat.add_sub_cancel] using
      add_pow_le (zero_le_one : (0 : ℝ) ≤ 1) (sq_nonneg r) (m+1)
  have hv : Real.exp (q i b s) ≤ Real.exp L * Real.exp (-2 * r ^ 2 / 5) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hw : ‖a i b s‖ ≤ L := by simpa using (haj i 0 (Nat.zero_le m)).2.1
    change a i b s - Q i b s ≤ _
    linarith [(le_abs_self (a i b s)).trans hw, hfloor i]
  have hm : 0 ≤ M := zero_le_one.trans hM
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ m + 1 by positivity)) hv (by positivity)
      (by rw [pow_mul]; positivity)) (Nat.cast_nonneg (Fintype.card (OrderedFinpartition m)))).trans
    (le_of_eq (by ring))

open Filter

variable {V : Type*} [TopologicalSpace V] [CompactSpace V] {H : ℝ}

/-- Uniform jet bounds over a compact family, for example over the sphere
of unit spatial directions and both path coordinates. -/
theorem compact_jets (a : ι → V → ℝ → ℝ → ℝ)
    (h : ∀ i j, j ≤ m →
      ContinuousOn (fun p : V × ℝ × ℝ => iteratedDeriv j (a i p.1 p.2.1) p.2.2)
        (Set.univ ×ˢ Icc 0 H ×ˢ Icc 0 S) ∧
      ContinuousOn (fun p : V × ℝ × ℝ =>
        deriv (fun w => iteratedDeriv j (a i p.1 w) p.2.2) p.2.1)
        (Set.univ ×ˢ Icc 0 H ×ˢ Icc 0 S)) :
    ∀ᶠ L : ℝ in atTop, ∀ i v b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S, ∀ j ≤ m,
      ‖iteratedDeriv j (a i v b) s‖ ≤ L ∧
      ‖deriv (fun w => iteratedDeriv j (a i v w) s) b‖ ≤ L := by
  have hc : IsCompact (Set.univ ×ˢ Icc 0 H ×ˢ Icc 0 S : Set (V × ℝ × ℝ)) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hall : ∀ᶠ L : ℝ in atTop, ∀ i (j : Fin (m+1)) v b, b ∈ Icc 0 H →
      ∀ s ∈ Icc 0 S, ‖iteratedDeriv j.val (a i v b) s‖ ≤ L ∧
        ‖deriv (fun w => iteratedDeriv j.val (a i v w) s) b‖ ≤ L := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨ha,hb⟩ := h i j.val (Nat.le_of_lt_succ j.isLt)
    obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn ha
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hb
    filter_upwards [eventually_ge_atTop A, eventually_ge_atTop B] with L hAL hBL
    intro v b hb s hs
    exact ⟨(hA (v,b,s) ⟨Set.mem_univ _,hb,hs⟩).trans hAL,
      (hB (v,b,s) ⟨Set.mem_univ _,hb,hs⟩).trans hBL⟩
  exact hall.mono fun _ hL i v b hb s hs j hj =>
    hL i ⟨j,Nat.lt_succ_of_le hj⟩ v b hb s hs

/-- Smoothness in scale and continuous jets, with first parameter derivatives,
on a compact parameter domain. -/
def RegularJets (m : ℕ) (S H : ℝ) (a : ι → V → ℝ → ℝ → ℝ) : Prop :=
  (∀ i v w, ∀ s ∈ Icc 0 S, ContDiffAt ℝ m (a i v w) s) ∧
  (∀ i v b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S, ∀ j ≤ m,
    DifferentiableAt ℝ (fun w => iteratedDeriv j (a i v w) s) b) ∧
  (∀ i j, j ≤ m →
      ContinuousOn (fun p : V × ℝ × ℝ => iteratedDeriv j (a i p.1 p.2.1) p.2.2)
        (Set.univ ×ˢ Icc 0 H ×ˢ Icc 0 S) ∧
      ContinuousOn (fun p : V × ℝ × ℝ =>
        deriv (fun w => iteratedDeriv j (a i p.1 w) p.2.2) p.2.1)
        (Set.univ ×ˢ Icc 0 H ×ˢ Icc 0 S))

/-- Uniform mixed bound from continuous jets on compact direction and
parameter sets. The half quadratic form at r times v is r² Q(v). -/
theorem compact_mixture (hS : 0 < S)
    (a Q : ι → V → ℝ → ℝ → ℝ)
    (ha : RegularJets m S H a) (hQ : RegularJets m S H Q)
    (hfloor : ∀ i v b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S, 2 / 5 ≤ Q i v b s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v (r : ℝ) b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S,
      let F := fun w => iteratedDerivWithin m
        (fun t => ∑ i, Real.exp (a i v w t - r ^ 2 * Q i v w t)) (Icc 0 S) s
      DifferentiableAt ℝ F b ∧ ‖deriv F b‖ ≤
        A * (1 + r ^ (2 * (m+1))) * Real.exp (-2 * r ^ 2 / 5) := by
  obtain ⟨L,hL,haL,hQL⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((compact_jets a ha.2.2).and (compact_jets Q hQ.2.2))).exists
  refine ⟨constant ι m L, constant_nonneg hL, ?_⟩
  intro v r b hb s hs
  refine mixture (m := m) (r := r) hS hs hL (fun i => a i v)
    (fun i w t => r ^ 2 * Q i v w t) (fun i w => ha.1 i v w s hs)
    (fun i w => contDiffAt_const.mul (hQ.1 i v w s hs))
    (fun i j hj => ⟨ha.2.1 i v b hb s hs j hj, haL i v b hb s hs j hj⟩) ?_ ?_
  · intro i j hj
    have hj' : (j : WithTop ℕ∞) ≤ m := by exact_mod_cast hj
    have eq (w : ℝ) : iteratedDeriv j (fun t => r ^ 2 * Q i v w t) s =
        r ^ 2 * iteratedDeriv j (Q i v w) s :=
      iteratedDeriv_const_mul ((hQ.1 i v w s hs).of_le hj') _
    have hd := hQ.2.1 i v b hb s hs j hj
    obtain ⟨h₁,h₂⟩ := hQL i v b hb s hs j hj
    simp only [eq]
    refine ⟨hd.const_mul _, ?_, ?_⟩
    · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg r), mul_comm L]
      exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg r)
    rw [deriv_const_mul _ hd, norm_mul, Real.norm_of_nonneg (sq_nonneg r), mul_comm L]
    exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg r)
  · intro i
    linarith [mul_le_mul_of_nonneg_left (hfloor i v b hb s hs) (sq_nonneg r)]


section Smooth

open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial scalar differentiation preserves joint smoothness. -/
private theorem partial_smooth {f : E → ℝ → ℝ} {g : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p, g p))
    (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun x => deriv (f x) (g x)) p := by
  have h := ContDiffAt.fderiv (f := f) (g := g) hf hg (by simp)
  exact h.clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- Joint smoothness of the scale jets. -/
theorem jet_smooth (a : E → ℝ → ℝ → ℝ) {p : E × ℝ × ℝ}
    (ha : ContDiffAt ℝ ∞ (fun x : E × ℝ × ℝ => a x.1 x.2.1 x.2.2) p) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun x : E × ℝ × ℝ => iteratedDeriv j (a x.1 x.2.1) x.2.2) p := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    refine partial_smooth
      (f := fun (x : E × ℝ × ℝ) t => iteratedDeriv j (a x.1 x.2.1) t)
      (g := fun x => x.2.2) ?_ contDiffAt_snd.snd
    exact ih.comp (f := fun x : (E × ℝ × ℝ) × ℝ => (x.1.1, x.1.2.1, x.2))
      (p,p.2.2) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))

/-- Smoothness of the parameter derivative of a scale jet. -/
theorem mixed_smooth (a : E → ℝ → ℝ → ℝ) {p : E × ℝ × ℝ}
    (ha : ContDiffAt ℝ ∞ (fun x : E × ℝ × ℝ => a x.1 x.2.1 x.2.2) p) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun x : E × ℝ × ℝ =>
      deriv (fun w => iteratedDeriv j (a x.1 w) x.2.2) x.2.1) p := by
  refine partial_smooth
    (f := fun (x : E × ℝ × ℝ) w => iteratedDeriv j (a x.1 w) x.2.2)
    (g := fun x => x.2.1) ?_ contDiffAt_snd.fst
  exact (jet_smooth a ha j).comp (f := fun x : (E × ℝ × ℝ) × ℝ => (x.1.1,x.2,x.1.2.2))
    (p,p.2.1) (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd))

omit [Fintype ι] [CompactSpace V] in
/-- Supply the compact-jet hypotheses using joint smoothness in the ambient
space, restricting the spatial variable to a continuous family of directions.
Outside the parameter interval only scale smoothness is needed. -/
theorem regular_of_smooth (a : ι → E → ℝ → ℝ → ℝ) (v : V → E)
    (hv : Continuous v)
    (ht : ∀ i u w, ∀ s ∈ Icc 0 S, ContDiffAt ℝ m (a i (v u) w) s)
    (ha : ∀ i u b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S,
      ContDiffAt ℝ ∞ (fun x : E × ℝ × ℝ => a i x.1 x.2.1 x.2.2) (v u,b,s)) :
    RegularJets m S H (fun i u => a i (v u)) := by
  have hc : Continuous (fun x : V × ℝ × ℝ => (v x.1,x.2)) :=
    (hv.comp continuous_fst).prodMk continuous_snd
  refine ⟨ht, ?_, ?_⟩
  · intro i u b hb s hs j _
    have hj := jet_smooth (a i) (ha i u b hb s hs) j
    exact (hj.comp (f := fun w : ℝ => (v u,w,s)) b
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt
        (by simp)
  · intro i j _
    constructor
    · rintro ⟨u,b,s⟩ ⟨_,hb,hs⟩
      exact ((jet_smooth (a i) (ha i u b hb s hs) j).continuousAt.comp
        (f := fun x : V × ℝ × ℝ => (v x.1,x.2)) (x := (u,b,s)) hc.continuousAt).continuousWithinAt
    · rintro ⟨u,b,s⟩ ⟨_,hb,hs⟩
      exact ((mixed_smooth (a i) (ha i u b hb s hs) j).continuousAt.comp
        (f := fun x : V × ℝ × ℝ => (v x.1,x.2)) (x := (u,b,s)) hc.continuousAt).continuousWithinAt

end Smooth

end Calibration.Envelope
