module

public import ANNS.ChapterI.ContinuousDual
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.LocallyConvex.Separation

/-! # ANNS I.6.11: closed ranges and annihilators

The book cites [Ru2, 4.14]. Here the range/annihilator identity is derived from
the Banach open mapping theorem and Hahn–Banach, without an external input.
-/

@[expose] public section

open Set Topology

namespace ANNS.Dual

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A transpose always annihilates the original kernel. -/
theorem range_transpose_le (T : X →L[ℂ] Y) :
    (transpose T).range ≤ annihilator T.ker := by
  rintro _ ⟨φ, rfl⟩ x hx
  change φ (T x) = 0
  have hx0 : T x = 0 := hx
  rw [hx0, map_zero]

/-- For a closed range, every continuous functional vanishing on the kernel is a transpose. -/
theorem range_transpose_of_isClosed [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) (hT : IsClosed (Set.range T)) :
    (transpose T).range = annihilator T.ker := by
  apply le_antisymm (range_transpose_le T)
  intro ψ hψ
  let : IsClosed (T.range : Set Y) := hT
  let : CompleteSpace T.range := hT.completeSpace_coe
  let e := T.toLinearMap.quotKerEquivRange
  let q := T.ker.liftQ ψ.toLinearMap hψ
  let g : T.range →ₗ[ℂ] ℂ := q.comp e.symm.toLinearMap
  have hg (x : X) : g (T.rangeRestrict x) = ψ x := by
    change q (e.symm (e (T.ker.mkQ x))) = ψ x
    rw [e.symm_apply_apply]
    rfl
  have hs : Function.Surjective T.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hc : Continuous g := (T.rangeRestrict.isQuotientMap hs).continuous_iff.mpr (by
    simpa only [Function.comp_def, hg] using ψ.continuous)
  obtain ⟨φ, hφ, _⟩ := exists_extension_norm_eq T.range (⟨g, hc⟩ : StrongDual ℂ T.range)
  refine ⟨φ, ContinuousLinearMap.ext fun x ↦ ?_⟩
  exact (hφ (T.rangeRestrict x)).trans (hg x)

/-- An annihilator is weak-star closed: it is an intersection of evaluation kernels. -/
theorem isClosed_weak_annihilator (M : Submodule ℂ X) :
    IsClosed {φ : WeakDual ℂ X | ∀ x ∈ M, φ x = 0} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_eq (WeakDual.eval_continuous x) continuous_const

/-- The closed-range hypothesis implies weak-star closedness of the transpose range. -/
theorem isClosed_range_weakTranspose [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) (hT : IsClosed (Set.range T)) :
    IsClosed (Set.range (weakTranspose T)) := by
  have heq : Set.range (weakTranspose T) =
      {φ : WeakDual ℂ X | ∀ x ∈ T.ker, φ x = 0} := by
    ext φ
    change WeakDual.toStrongDual φ ∈ (transpose T).range ↔ _
    rw [range_transpose_of_isClosed T hT]
    rfl
  rw [heq]
  exact isClosed_weak_annihilator T.ker

/-- Weak-star closedness implies norm closedness of the same transpose range. -/
theorem isClosed_range_transpose_of_weak (T : X →L[ℂ] Y)
    (hT : IsClosed (Set.range (weakTranspose T))) :
    IsClosed (Set.range (transpose T)) :=
  hT.preimage NormedSpace.Dual.toWeakDual_continuous

/-- The other annihilator identity when the actual range is closed. -/
theorem range_of_isClosed (T : X →L[ℂ] Y) (hT : IsClosed (Set.range T)) :
    T.range = preannihilator (transpose T).ker := by
  rw [← closure_range]
  exact Submodule.ext fun y ↦ by
    change y ∈ Set.range T ↔ y ∈ closure (Set.range T)
    rw [hT.closure_eq]

/-- A real-part bound on a ball controls a complex functional's norm.
The harmless factor two avoids choosing a complex phase. -/
theorem norm_le_of_re_bound (f : StrongDual ℂ X) {R u : ℝ}
    (hR : 0 ≤ R) (hu : 0 ≤ u) (h : ∀ x, ‖x‖ ≤ R → (f x).re ≤ u) :
    R * ‖f‖ ≤ 2 * u := by
  have hre (x : X) (hx : ‖x‖ ≤ R) : |(f x).re| ≤ u := by
    apply abs_le.mpr
    constructor
    · have hn := h (-x) (by simpa using hx)
      simpa only [map_neg, Complex.neg_re, neg_le] using hn
    · exact h x hx
  have him (x : X) (hx : ‖x‖ ≤ R) : |(f x).im| ≤ u := by
    have hi := hre (Complex.I • x) (by simpa only [norm_smul, Complex.norm_I, one_mul] using hx)
    simpa [map_smul, Complex.mul_re] using hi
  have hb : ‖(R : ℂ) • f‖ ≤ 2 * u := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hrx : ‖(R : ℂ) • x‖ ≤ R := by simp [norm_smul, hx, abs_of_nonneg hR]
    calc
      ‖((R : ℂ) • f) x‖ = ‖f ((R : ℂ) • x)‖ := by simp
      _ ≤ |(f ((R : ℂ) • x)).re| + |(f ((R : ℂ) • x)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 * u := by linarith [hre _ hrx, him _ hrx]
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR] using hb

/-- A lower bound on the transpose gives uniformly bounded approximate preimages. -/
theorem exists_approx_preimage_of_transpose_bound (T : X →L[ℂ] Y) {C : ℝ}
    (hC : 0 < C) (hbound : ∀ φ : StrongDual ℂ Y, ‖φ‖ ≤ C * ‖transpose T φ‖) :
    ∀ y, ∃ x, ‖y - T x‖ ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ (4 * C) * ‖y‖ := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, by simp, by simp⟩
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let R := (4 * C) * ‖y‖
  have hR : 0 < R := by positivity
  have hycl : y ∈ closure (T '' Metric.closedBall 0 R) := by
    by_contra hn
    obtain ⟨φ, u, hu, hyu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      ((convex_closedBall (0 : X) R).linear_image (T.restrictScalars ℝ).toLinearMap).closure
      isClosed_closure hn
    have h0 : 0 < u := by
      have := hu 0 (subset_closure ⟨0, by simpa using hR.le, map_zero T⟩)
      simpa using this
    have hφ : R * ‖transpose T φ‖ ≤ 2 * u := norm_le_of_re_bound _ hR.le h0.le
      (fun x hx ↦ (hu (T x) (subset_closure ⟨x, by simpa using hx, rfl⟩)).le)
    have hφy := φ.le_opNorm y
    have hb := mul_le_mul_of_nonneg_right (hbound φ) (norm_nonneg y)
    have hre := Complex.re_le_norm (φ y)
    change (φ y).re > u at hyu
    dsimp [R] at hφ
    nlinarith
  obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp hycl (‖y‖ / 2) (by positivity)
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨x, ?_, by simpa [R] using hx⟩
  have : ‖y - T x‖ < ‖y‖ / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hzy
  linarith

/-- Summing successive corrections turns uniformly controlled approximate preimages into
exact preimages. This is the geometric-series argument in the Banach open mapping proof. -/
theorem surjective_of_approx_preimages [CompleteSpace X] (T : X →L[ℂ] Y)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, ∃ x, ‖y - T x‖ ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    Function.Surjective T := by
  classical
  choose g hgerr hgnorm using h
  intro y
  let r : ℕ → Y := fun n ↦ (fun z ↦ z - T (g z))^[n] y
  have hr0 : r 0 = y := rfl
  have hrs (n : ℕ) : r (n + 1) = r n - T (g (r n)) :=
    Function.iterate_succ_apply' _ _ _
  have hr (n : ℕ) : ‖r n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    induction n with
    | zero => simp [hr0]
    | succ n ih =>
      rw [hrs, pow_succ']
      exact (hgerr (r n)).trans (by nlinarith)
  have hsum : Summable (fun n ↦ ‖g (r n)‖) :=
    (summable_geometric_two.mul_left (C * ‖y‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hgnorm (r n)).trans (by nlinarith [hr n]))
  have hpartial (n : ℕ) : T (∑ i ∈ Finset.range n, g (r i)) = y - r n := by
    induction n with
    | zero => simp [hr0]
    | succ n ih => rw [Finset.sum_range_succ, map_add, ih, hrs]; abel
  have hrzero : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero (fun _ ↦ norm_nonneg _) hr
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖y‖
  refine ⟨∑' n, g (r n), ?_⟩
  have ht := T.continuous.continuousAt.tendsto.comp hsum.of_norm.hasSum.tendsto_sum_nat
  simp only [Function.comp_def, hpartial] at ht
  exact tendsto_nhds_unique ht (by simpa using tendsto_const_nhds.sub hrzero)

/-- A bounded-below transpose forces the original map to be onto. -/
theorem surjective_of_transpose_bound [CompleteSpace X] (T : X →L[ℂ] Y) {C : ℝ}
    (hC : 0 < C) (hbound : ∀ φ : StrongDual ℂ Y, ‖φ‖ ≤ C * ‖transpose T φ‖) :
    Function.Surjective T :=
  surjective_of_approx_preimages T (by positivity)
    (exists_approx_preimage_of_transpose_bound T hC hbound)

/-- Norm closedness of the transpose range forces norm closedness of the original range. -/
theorem isClosed_range_of_transpose [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) (hT : IsClosed (Set.range (transpose T))) :
    IsClosed (Set.range T) := by
  let M := T.range.topologicalClosure
  let : IsClosed (M : Set Y) := T.range.isClosed_topologicalClosure
  let : CompleteSpace M := T.range.isClosed_topologicalClosure.completeSpace_coe
  let S : X →L[ℂ] M := T.codRestrict M (fun x ↦ T.range.le_topologicalClosure ⟨x, rfl⟩)
  have hr : (transpose S).range = (transpose T).range := by
    apply le_antisymm
    · rintro _ ⟨φ, rfl⟩
      obtain ⟨ψ, hψ, _⟩ := exists_extension_norm_eq M φ
      exact ⟨ψ, ContinuousLinearMap.ext fun x ↦ hψ (S x)⟩
    · rintro _ ⟨φ, rfl⟩
      exact ⟨φ.comp M.subtypeL, rfl⟩
  have hi : Function.Injective (transpose S) := by
    intro φ ψ heq
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq M (φ - ψ)
    have hgT : Set.range T ⊆ (g.ker : Set Y) := by
      rintro _ ⟨x, rfl⟩
      change g (S x) = 0
      rw [hg (S x)]
      change φ (S x) - ψ (S x) = 0
      exact sub_eq_zero.mpr (congrArg (fun f : StrongDual ℂ X ↦ f x) heq)
    have hgM := closure_minimal hgT g.isClosed_ker
    apply ContinuousLinearMap.ext
    intro x
    apply sub_eq_zero.mp
    change (φ - ψ) x = 0
    rw [← hg x]
    exact hgM x.property
  have hS : IsClosed (Set.range (transpose S)) := by
    change IsClosed ((transpose S).range : Set (StrongDual ℂ X))
    rw [hr]
    exact hT
  obtain ⟨K, hK⟩ := (transpose S).antilipschitz_of_injective_of_isClosed_range hi hS
  have hs : Function.Surjective S := surjective_of_transpose_bound S
      (C := (K : ℝ) + 1) (by positivity) (fun φ ↦ by
    have hk := hK.le_mul_dist φ 0
    simp only [dist_zero_right, map_zero] at hk
    nlinarith [norm_nonneg (transpose S φ)])
  have heq : Set.range T = (M : Set Y) := by
    apply Set.Subset.antisymm
    · exact T.range.le_topologicalClosure
    · intro y hy
      obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  rw [heq]
  exact T.range.isClosed_topologicalClosure

end ANNS.Dual

namespace ANNS.ChapterI

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]

/-- I.6.11(i) ⇔ (ii): norm closed range iff weak-star closed transpose range. -/
theorem theorem_6_11_i_iff_ii (T : X →L[ℂ] Y) :
    IsClosed (Set.range T) ↔ IsClosed (Set.range (Dual.weakTranspose T)) :=
  ⟨Dual.isClosed_range_weakTranspose T, fun h ↦
    Dual.isClosed_range_of_transpose T (Dual.isClosed_range_transpose_of_weak T h)⟩

/-- I.6.11(i) ⇔ (iii): norm closedness is equivalent for a map and its transpose. -/
theorem theorem_6_11_i_iff_iii (T : X →L[ℂ] Y) :
    IsClosed (Set.range T) ↔ IsClosed (Set.range (Dual.transpose T)) :=
  ⟨fun h ↦ Dual.isClosed_range_transpose_of_weak T (Dual.isClosed_range_weakTranspose T h),
    Dual.isClosed_range_of_transpose T⟩

/-- I.6.11: the two annihilator identities for actual (closed) ranges. -/
theorem theorem_6_11_annihilators (T : X →L[ℂ] Y) (hT : IsClosed (Set.range T)) :
    T.range = Dual.preannihilator (Dual.transpose T).ker ∧
    (Dual.transpose T).range = Dual.annihilator T.ker :=
  ⟨Dual.range_of_isClosed T hT, Dual.range_transpose_of_isClosed T hT⟩

end ANNS.ChapterI
