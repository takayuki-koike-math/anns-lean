module

public import ANNS.ChapterIII.SerreLiftLimit
public import ANNS.ChapterI.StrongQuotientDual

/-! # ANNS III.2.132. The bounded-lifting condition of I.6.52 for Schwartz spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]

variable [CompleteSpace E] [FirstCountableTopology E]
    [Module ℝ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

variable {F : Type} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
    [IsUniformAddGroup F] [T2Space F]

theorem lift_totallyBounded (π : E →L[ℂ] F) (s : Surjective π) (o : IsOpenMap π)
    {K : Set F} (h : TotallyBounded K) :
    ∃ D : Set E, TotallyBounded D ∧ K ⊆ π '' D := by
  obtain ⟨u,b,d⟩ := exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset ℝ E
  exact lift_with_basis π.toLinearMap.toAddMonoidHom π.continuous s o b
    (fun n => (d n).2.2.1) (fun n => (d n).2.2.2) h

variable [ContinuousSMul ℂ E]

theorem IsSchwartz.boundedLifts (h : IsSchwartz E) (S : Submodule ℂ E) :
    ANNS.QuotientDual.BoundedLifts S := by
  let : IsClosed (S.topologicalClosure : Set E) := S.isClosed_topologicalClosure
  let : UniformSpace (E ⧸ S.topologicalClosure) :=
    ANNS.Frechet.quotientUniformity S.topologicalClosure
  let : IsUniformAddGroup (E ⧸ S.topologicalClosure) :=
    isUniformAddGroup_of_addCommGroup
  intro K hK
  have t := h.quotient S.topologicalClosure.mkQL S.topologicalClosure.isOpenMap_mkQ
  obtain ⟨D,d,e⟩ := lift_totallyBounded S.topologicalClosure.mkQL
    S.topologicalClosure.mkQ_surjective S.topologicalClosure.isOpenMap_mkQ
    (t.totallyBounded hK)
  exact ⟨D,d.isVonNBounded ℂ,e⟩

theorem IsSchwartz.continuous_descend (h : IsSchwartz E) (S : Submodule ℂ E) :
    Continuous (ANNS.QuotientDual.descend S) :=
  ANNS.QuotientDual.continuous_descend S (h.boundedLifts S)

end ANNS.ChapterIII.SupportDuality
