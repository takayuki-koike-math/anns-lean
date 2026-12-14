module

public import ANNS.Foundations
public import ANNS.ChapterI.SmoothFunctionTopology
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Non-normability of C∞(U), ANNS I.6.41

A finite family of compact derivative seminorms misses a nonzero smooth
bump supported elsewhere in U. Consequently no continuous seminorm can
define this Hausdorff topology. The argument includes every nonempty open
set in a positive-dimensional finite-dimensional real normed space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Metric
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
variable {U : Set E} (hU : IsOpen U) (hUn : U.Nonempty) (K : CompactCover U)
include hU hUn

omit [FiniteDimensional ℝ E] in
/-- No compact subset exhausts a nonempty open set of positive dimension. -/
theorem exists_outside_compact {A : Set E} (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ x ∈ U, x ∉ A := by
  by_contra! h
  have heq : A = U := Subset.antisymm hAU h
  have hc : IsCompact U := heq ▸ hA
  have hu : U = univ := (show IsClopen U from ⟨hc.isClosed, hU⟩).eq_univ hUn
  exact noncompact_univ E (hu ▸ hc)

/-- Every finite set of defining seminorms has a nonzero common kernel element. -/
theorem exists_common_kernel (s : Finset (ℕ × ℕ)) :
    ∃ f : Space hU K, f ≠ 0 ∧ ∀ i ∈ s, seminorm hU K i f = 0 := by
  classical
  let A : Set E := ⋃ i ∈ s, K.sets i.1
  have hA : IsCompact A := s.finite_toSet.isCompact_biUnion (fun i _ ↦ K.compact i.1)
  have hAU : A ⊆ U := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hx
    exact K.subset i.1 hi
  obtain ⟨x, hxU, hxA⟩ := exists_outside_compact hU hUn hA hAU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hU.inter hA.isClosed.isOpen_compl).mem_nhds ⟨hxU, hxA⟩)
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hbsub : closedBall x (r / 2) ⊆ U \ A :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hbzero {y : E} (hy : y ∉ closedBall x (r / 2)) : b y = 0 := by
    apply b.zero_of_le_dist
    exact (not_le.mp hy).le
  let f : Functions U := ⟨fun y ↦ (b y : ℂ),
    (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffOn, by
      intro y hy
      have hny : y ∉ closedBall x (r / 2) := fun h ↦ hy (hbsub h).1
      simp [hbzero hny]⟩
  refine ⟨f, ?_, ?_⟩
  · intro hf
    have he := congrArg (fun g : Functions U ↦ g.val x) hf
    have hb : b x = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    simp [f, hb] at he
  · intro i hi
    have hjet : jetLinearMap hU K i.1 i.2 f = 0 := by
      apply ContinuousMap.ext
      intro y
      have hyA : y.val ∈ A := mem_iUnion₂.mpr ⟨i, hi, y.property⟩
      have hny : y.val ∉ closedBall x (r / 2) := fun h ↦ (hbsub h).2 hyA
      have hev : f.val =ᶠ[𝓝 y.val] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hny] with z hz
        change (b z : ℂ) = 0
        rw [hbzero hz, Complex.ofReal_zero]
      have hd := (hev.filter_mono (nhdsWithin_le_nhds (s := U))).iteratedFDerivWithin_eq
        (𝕜 := ℝ) hev.self_of_nhds i.2
      change iteratedFDerivWithin ℝ i.2 f.val U y.val = 0
      simpa only [iteratedFDerivWithin_zero, Pi.zero_apply] using hd
    change ‖jetLinearMap hU K i.1 i.2 f‖ = 0
    rw [hjet]
    exact map_zero (normSeminorm ℂ C(K.sets i.1, E [×i.2]→L[ℝ] ℂ))

/-- I.6.41: no norm induces the smooth-function topology on a nonempty open domain. -/
theorem not_isNormableSpace : ¬ IsNormableSpace ℂ (Space hU K) := by
  intro hn
  obtain ⟨q, hq⟩ := hn.withSeminorms'
  obtain ⟨s, C, _, hb⟩ := q.bound_of_continuous (withSeminorms hU K) (hq.continuous_seminorm ())
  obtain ⟨f, hf, hs⟩ := exists_common_kernel hU hUn K s
  obtain ⟨i, hi⟩ := hq.separating_of_T1 f hf
  apply hi
  apply le_antisymm _ (apply_nonneg q f)
  have hz : (s.sup (seminorm hU K)) f = 0 := by
    rw [Seminorm.finset_sup_apply]
    apply NNReal.coe_eq_zero.mpr
    apply Finset.sup_eq_zero.mpr
    intro i hi
    exact Subtype.ext (hs i hi)
  have h := hb f
  change q f ≤ (C : ℝ) * (s.sup (seminorm hU K)) f at h
  rw [hz, mul_zero] at h
  exact h

/-- In particular, this actual smooth-function space is infinite-dimensional. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℂ (Space hU K) := by
  intro h
  let := h
  exact not_isNormableSpace hU hUn K isNormableSpace_of_finiteDimensional

end ANNS.SmoothFunctions
