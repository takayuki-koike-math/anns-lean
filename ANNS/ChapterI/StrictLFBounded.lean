module

public import ANNS.ChapterI.LocallyConvex
public import ANNS.ChapterI.TVSBoundedness
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Bounded sets in countable strict locally convex limits

The stages below carry their actual subspace topologies. `IsFinal` is the
locally convex final-topology property, not a boundedness hypothesis.
The proof separates points from closed stages and assembles the resulting
functionals into a continuous map to bounded sequences. This gives the
bounded-stage assertion of Dieudonne--Schwartz, as quoted before ANNS I.6.44.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace
open scoped Pointwise

namespace ANNS.StrictLF

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [tE : TopologicalSpace E]

/-- The given topology is the finest locally convex vector topology making all stage maps continuous. -/
def IsFinal (S : ℕ → Submodule ℝ E) : Prop :=
  ∀ t : TopologicalSpace E,
    @IsTopologicalAddGroup E t _ → @ContinuousSMul ℝ E _ _ t →
    @LocallyConvexSpace ℝ E _ _ _ _ t →
    (∀ n, @Continuous (S n) E (induced Subtype.val tE) t (S n).subtype) → tE ≤ t

theorem IsFinal.continuous {S : ℕ → Submodule ℝ E} (h : IsFinal S)
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (f : E →ₗ[ℝ] F) (hf : ∀ n, Continuous (f ∘ (S n).subtype)) : Continuous f := by
  rw [continuous_iff_le_induced]
  apply h (induced f inferInstance) (isTopologicalAddGroup_induced f)
    (continuousSMul_induced f) (.induced f)
  intro n
  exact continuous_induced_rng.mpr (hf n)

section Separating
variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

omit [ContinuousSMul ℝ E] in
/-- Quotients retain local convexity for the actual quotient topology. -/
theorem quotient_locallyConvex (S : Submodule ℝ E) : LocallyConvexSpace ℝ (E ⧸ S) := by
  have h := (LocallyConvexSpace.convex_basis_zero ℝ E).map S.mkQ
  rw [S.isOpenQuotientMap_mkQ.map_nhds_eq, map_zero] at h
  exact LocallyConvexSpace.ofBasisZero ℝ (E ⧸ S) _ _ h
    (fun V hV ↦ hV.2.linear_image S.mkQ)

/-- A continuous real functional vanishes on a closed stage and takes value one at an outside point. -/
theorem separating_stage (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    {x : E} (hx : x ∉ S) :
    ∃ f : E →L[ℝ] ℝ, (∀ y ∈ S, f y = 0) ∧ f x = 1 := by
  let := hS
  let : LocallyConvexSpace ℝ (E ⧸ S) := quotient_locallyConvex S
  have hxq : S.mkQ x ≠ 0 := by simpa using hx
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℝ) hxq
  refine ⟨g.comp S.mkQL, fun y hy ↦ ?_, hg⟩
  change g (S.mkQ y) = 0
  simp only [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hy, map_zero]

end Separating

section Diagonal
variable (S : ℕ → Submodule ℝ E) (hm : Monotone S) (hcover : ∀ x : E, ∃ n, x ∈ S n)
variable (l : ℕ → E →L[ℝ] ℝ) (hl : ∀ n x, x ∈ S n → l n x = 0)

include hm hl in
theorem evaluation_bound {k : ℕ} {x : E} (hx : x ∈ S k) (i : ℕ) :
    ‖l i x‖ ≤ ∑ j ∈ Finset.range k, ‖l j x‖ := by
  by_cases hi : i < k
  · exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (l j x)) (Finset.mem_range.mpr hi)
  · rw [hl i x (hm (Nat.le_of_not_gt hi) hx), norm_zero]
    exact Finset.sum_nonneg (fun j _ ↦ norm_nonneg (l j x))

/-- The diagonal evaluation map is bounded at each vector, since its tail is zero. -/
def diagonal : E →ₗ[ℝ] BoundedContinuousFunction ℕ ℝ where
  toFun x := BoundedContinuousFunction.ofNormedAddCommGroup (fun i ↦ l i x)
    (continuous_of_discreteTopology) (∑ j ∈ Finset.range (hcover x).choose, ‖l j x‖)
    (evaluation_bound S hm l hl (hcover x).choose_spec)
  map_add' x y := by ext i; exact map_add (l i) x y
  map_smul' c x := by ext i; exact map_smul (l i) c x

theorem diagonal_apply (x : E) (i : ℕ) : diagonal S hm hcover l hl x i = l i x := rfl

theorem diagonal_continuous_stage [IsTopologicalAddGroup E] (k : ℕ) :
    Continuous ((diagonal S hm hcover l hl) ∘ (S k).subtype) := by
  let f := (diagonal S hm hcover l hl).comp (S k).subtype
  let q : Seminorm ℝ (S k) := (normSeminorm ℝ (BoundedContinuousFunction ℕ ℝ)).comp f
  let p : Seminorm ℝ (S k) := ∑ j ∈ Finset.range k,
    (normSeminorm ℝ ℝ).comp ((l j).toLinearMap.comp (S k).subtype)
  have hp_apply (x : S k) : p x = ∑ j ∈ Finset.range k, ‖l j x‖ := by
    change FunLike.coeAddMonoidHom _ _ _
      (∑ j ∈ Finset.range k, (normSeminorm ℝ ℝ).comp ((l j).toLinearMap.comp (S k).subtype)) x = _
    rw [map_sum]
    simp only [Finset.sum_apply]
    rfl
  have hp : Continuous p := by
    rw [show (p : S k → ℝ) = (fun x : S k ↦ ∑ j ∈ Finset.range k, ‖l j x.val‖) from funext hp_apply]
    exact continuous_finsetSum (Finset.range k)
      (fun j _ ↦ ((l j).continuous.comp continuous_subtypeVal).norm)
  have hq : Continuous q := Seminorm.continuous_of_le hp (by
    intro x
    rw [hp_apply]
    change ‖diagonal S hm hcover l hl x.val‖ ≤ ∑ j ∈ Finset.range k, ‖l j x.val‖
    apply (BoundedContinuousFunction.norm_le (Finset.sum_nonneg (fun j _ ↦ norm_nonneg (l j x.val)))).mpr
    exact evaluation_bound S hm l hl x.property)
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := hq.tendsto 0
  rw [map_zero] at ht
  exact ht

end Diagonal

section Bounded
variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- A bounded set in a countable locally convex limit of closed embedded stages lies in one stage. -/
theorem bounded_subset_stage (S : ℕ → Submodule ℝ E) (hm : Monotone S)
    (hcover : ∀ x : E, ∃ n, x ∈ S n) (hc : ∀ n, IsClosed (S n : Set E))
    (hfinal : IsFinal S) {B : Set E} (hB : Bornology.IsVonNBounded ℝ B) :
    ∃ n, B ⊆ S n := by
  classical
  by_contra hn
  have hnot : ∀ n, ∃ x ∈ B, x ∉ S n := fun n ↦ not_subset.mp (fun hs ↦ hn ⟨n, hs⟩)
  choose x hxB hxS using hnot
  choose g hg0 hg1 using fun n ↦ separating_stage (S n) (hc n) (hxS n)
  let l (n : ℕ) : E →L[ℝ] ℝ := (n : ℝ) • g n
  have hl : ∀ n y, y ∈ S n → l n y = 0 := by
    intro n y hy
    simp [l, hg0 n y hy]
  let f := diagonal S hm hcover l hl
  have hf : Continuous f := hfinal.continuous f (diagonal_continuous_stage S hm hcover l hl)
  let F : E →L[ℝ] BoundedContinuousFunction ℕ ℝ := ⟨f, hf⟩
  obtain ⟨r, hr⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp (hB.image F)
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hnle : (n : ℝ) ≤ ‖F (x n)‖ := by
    have h := (F (x n)).norm_coe_le_norm n
    change ‖l n (x n)‖ ≤ _ at h
    simpa [l, hg1 n] using h
  exact (not_lt_of_ge (hnle.trans (hr _ (mem_image_of_mem F (hxB n))))) hn

/-- The complete bounded-stage characterization, using each stage's inherited topology. -/
theorem bounded_iff (S : ℕ → Submodule ℝ E) (hm : Monotone S)
    (hcover : ∀ x : E, ∃ n, x ∈ S n) (hc : ∀ n, IsClosed (S n : Set E))
    (hfinal : IsFinal S) (B : Set E) :
    Bornology.IsVonNBounded ℝ B ↔
      ∃ n, B ⊆ S n ∧ Bornology.IsVonNBounded ℝ ((S n).subtype ⁻¹' B) := by
  constructor
  · intro hB
    obtain ⟨n, hn⟩ := bounded_subset_stage S hm hcover hc hfinal hB
    refine ⟨n, hn, Topology.IsInducing.subtypeVal.isVonNBounded (f := (S n).subtype) ?_⟩
    exact hB.subset (image_preimage_subset _ _)
  · rintro ⟨n, hn, hB⟩
    have heq : (S n).subtype '' ((S n).subtype ⁻¹' B) = B := by
      exact image_preimage_eq_of_subset (fun x hx ↦ ⟨⟨x, hn hx⟩, rfl⟩)
    rw [← heq]
    exact hB.image (S n).subtypeL

end Bounded

end ANNS.StrictLF
