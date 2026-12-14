module

public import ANNS.ChapterI.DualAnnihilator
public import ANNS.ChapterI.FrechetOpenMapping
public import ANNS.ChapterI.MackeyBoundedness
public import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded

/-! # ANNS I.6.48: the Frechet closed-range theorem

The converse uses Mackey boundedness and the bornological property of
first-countable topological vector spaces. No closed-range theorem is
assumed. The quotient and range always carry their actual quotient and
subspace topologies.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.Frechet

section Topological
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

theorem quotientRange_continuous (f : E →L[ℂ] F) :
    Continuous f.toLinearMap.quotKerEquivRange := by
  apply f.ker.isQuotientMap_mkQ.continuous_iff.mpr
  exact f.rangeRestrict.continuous

/-- An open map to its image identifies the kernel quotient with that image. -/
def quotientRangeEquivOfOpen [IsTopologicalAddGroup E] (f : E →L[ℂ] F)
    (ho : IsOpenMap f.rangeRestrict) : (E ⧸ f.ker) ≃L[ℂ] f.range where
  toLinearEquiv := f.toLinearMap.quotKerEquivRange
  continuous_toFun := quotientRange_continuous f
  continuous_invFun := f.toLinearMap.quotKerEquivRange.toEquiv.continuous_symm_iff.mpr
    (IsOpenMap.of_comp f.ker.mkQL.continuous f.ker.mkQ_surjective ho)

/-- Hahn–Banach turns openness onto the image into exactness of the transposed map. -/
theorem transpose_range_eq_annihilator_of_open [IsTopologicalAddGroup E]
    [PolynormableSpace ℂ F] (f : E →L[ℂ] F) (ho : IsOpenMap f.rangeRestrict) :
    (DualPair.weakTranspose f).range = DualPair.weakAnnihilator f.ker := by
  apply le_antisymm (DualPair.transpose_range_le_annihilator f)
  intro l hl
  let ql : E ⧸ f.ker →L[ℂ] ℂ := f.ker.liftQL l hl
  let e := quotientRangeEquivOfOpen f ho
  let r := ql.comp e.symm.toContinuousLinearMap
  obtain ⟨k, hk⟩ := StrongDual.exists_extension f.range r
  refine ⟨k, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  calc
    DualPair.weakTranspose f k x = k (f x) := rfl
    _ = r (f.rangeRestrict x) := hk (f.rangeRestrict x)
    _ = l x := by
      change ql (e.symm (e (f.ker.mkQ x))) = l x
      rw [e.symm_apply_apply]
      rfl

/-- Weak-star closedness makes the inverse quotient-to-range map continuous. -/
theorem inverse_quotientRange_continuous [IsTopologicalAddGroup E]
    [PolynormableSpace ℂ E] [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]
    [PolynormableSpace ℂ F] [T2Space F] [FirstCountableTopology F]
    (f : E →L[ℂ] F)
    (hc : IsClosed ((DualPair.weakTranspose f).range : Set (WeakDual ℂ E))) :
    Continuous f.toLinearMap.quotKerEquivRange.symm := by
  let : PolynormableSpace ℂ (E ⧸ f.ker) :=
    (quotient_withSeminorms (PolynormableSpace.withSeminorms ℂ E) f.ker).toPolynormableSpace
  have hr : (DualPair.weakTranspose f).range = DualPair.weakAnnihilator f.ker :=
    hc.submodule_topologicalClosure_eq.symm.trans (DualPair.closure_transpose_range f)
  let e := f.toLinearMap.quotKerEquivRange
  let : FirstCountableTopology f.range :=
    Topology.IsInducing.firstCountableTopology (f := f.range.subtype) .subtypeVal
  apply e.symm.toLinearMap.continuous_of_locally_bounded
  intro B hB
  rw [← TVS.bounded_iff_isVonNBounded,
    TVS.bounded_iff_seminorm_bddAbove (PolynormableSpace.withSeminorms ℂ (E ⧸ f.ker))]
  intro p
  apply TVS.seminorm_bounded_of_dual_bounded (p := p.val) ?_ p.property
  intro l
  have hl : l.comp f.ker.mkQL ∈ DualPair.weakAnnihilator f.ker := by
    intro x hx
    change l (f.ker.mkQ x) = 0
    rw [show f.ker.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
  rw [← hr] at hl
  obtain ⟨k, hk⟩ := hl
  let r : f.range →L[ℂ] ℂ := k.comp f.range.subtypeL
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    ((NormedSpace.isVonNBounded_iff ℂ).mp (hB.image r))
  refine ⟨C, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx⟩ := y.property
  have he : y = e (f.ker.mkQ x) := Subtype.ext hx.symm
  change ‖l (e.symm y)‖ ≤ C
  rw [he, e.symm_apply_apply]
  have hv := congrArg (fun a : WeakDual ℂ E ↦ a x) hk
  change k (f x) = l (f.ker.mkQ x) at hv
  rw [← hv]
  exact hC _ ⟨y, hy, congrArg k hx.symm⟩

end Topological

section Complete
variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
variable [AddCommGroup F] [Module ℂ F]
variable [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [FirstCountableTopology E]
variable [PolynormableSpace ℂ E]
variable [UniformSpace F] [IsUniformAddGroup F] [T2Space F] [FirstCountableTopology F]
variable [ContinuousSMul ℂ F] [PolynormableSpace ℂ F]

/-- The difficult implication of I.6.48; completeness of the target is unnecessary here. -/
theorem closed_range_of_closed_transpose (f : E →L[ℂ] F)
    (hc : IsClosed ((DualPair.weakTranspose f).range : Set (WeakDual ℂ E))) :
    IsClosed (f.range : Set F) := by
  let : UniformSpace (E ⧸ f.ker) := quotientUniformity f.ker
  let : IsUniformAddGroup (E ⧸ f.ker) := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace (E ⧸ f.ker) :=
    QuotientAddGroup.completeSpace_right E f.ker.toAddSubgroup
  let : IsUniformAddGroup f.range := f.range.toAddSubgroup.isUniformAddGroup
  let e : (E ⧸ f.ker) ≃L[ℂ] f.range :=
    { toLinearEquiv := f.toLinearMap.quotKerEquivRange
      continuous_toFun := quotientRange_continuous f
      continuous_invFun := inverse_quotientRange_continuous f hc }
  have hcomp := (e.isUniformEmbedding.isComplete_range)
  rw [e.surjective.range_eq] at hcomp
  let : CompleteSpace f.range := completeSpace_iff_isComplete_univ.mpr hcomp
  exact (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace f.range)).isClosed

variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
variable [Module ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- I.6.48's topological first isomorphism theorem for a closed Frechet range. -/
def closedRangeEquiv (f : E →L[ℂ] F) (hc : IsClosed (f.range : Set F)) :
    (E ⧸ f.ker) ≃L[ℂ] f.range := by
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  let : CompleteSpace f.range := hc.isComplete.completeSpace_coe
  let : IsUniformAddGroup f.range := f.range.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology f.range :=
    Topology.IsInducing.firstCountableTopology (f := f.range.subtype) .subtypeVal
  let : ContinuousSMul ℝ f.range := IsScalarTower.continuousSMul ℂ
  exact quotientRangeEquivOfOpen f
    (ANNS.FrechetOpen.isOpenMap_frechet (f.rangeRestrict.restrictScalars ℝ)
      (fun y ↦ by obtain ⟨x, hx⟩ := y.property; exact ⟨x, Subtype.ext hx⟩))

/-- ANNS I.6.48: closed range if and only if the transpose range is weak-star closed. -/
theorem closed_range_iff_closed_transpose (f : E →L[ℂ] F) :
    IsClosed (f.range : Set F) ↔
      IsClosed ((DualPair.weakTranspose f).range : Set (WeakDual ℂ E)) := by
  constructor
  · intro hc
    have ho : IsOpenMap f.rangeRestrict := by
      have he : (closedRangeEquiv f hc) ∘ f.ker.mkQ = f.rangeRestrict := by
        funext x
        rfl
      rw [← he]
      exact (closedRangeEquiv f hc).isOpenMap.comp f.ker.isOpenQuotientMap_mkQ.isOpenMap
    rw [transpose_range_eq_annihilator_of_open f ho]
    exact DualPair.weakAnnihilator_closed f.ker
  · exact closed_range_of_closed_transpose f

end Complete
end ANNS.Frechet
