module

public import ANNS.ChapterI.StrongClosedTranspose
public import Mathlib.LinearAlgebra.Projection

/-! # ANNS I.6.55: finite codimension and closed range

The shared algebraic step uses a complement and the actual open quotient
map. Closedness is checked on its saturated preimage, so no assertion
about arbitrary images of closed sets under open maps is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.FiniteCodimension

section Topological
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- Adding a complement to the source makes the original map surjective. -/
theorem coprod_surjective (f : E →L[ℂ] F) (V : Submodule ℂ F) (hv : IsCompl f.range V) :
    Surjective (f.coprod V.subtypeL) := by
  apply LinearMap.range_eq_top.mp
  change (f.toLinearMap.coprod V.subtype).range = ⊤
  rw [LinearMap.range_coprod, Submodule.range_subtype]
  exact hv.sup_eq_top

/-- The open quotient argument common to both versions of I.6.55. -/
theorem closed_range_of_open_coprod [T2Space F] (f : E →L[ℂ] F)
    (V : Submodule ℂ F) (hv : IsCompl f.range V) (ho : IsOpenMap (f.coprod V.subtypeL)) :
    IsClosed (f.range : Set F) := by
  have hq := ho.isQuotientMap (f.coprod V.subtypeL).continuous (coprod_surjective f V hv)
  apply hq.isCoinducing.isClosed_preimage.mp
  have he : (f.coprod V.subtypeL) ⁻¹' (f.range : Set F) =
      {p : E × V | p.2 = 0} := by
    ext p
    constructor
    · intro hp
      have hmem : p.2.val ∈ f.range := by
        have hh := f.range.sub_mem hp (f.mem_range_self p.1)
        change f p.1 + p.2.val - f p.1 ∈ f.range at hh
        simpa only [add_sub_cancel_left] using hh
      have hz : p.2.val = 0 := hv.disjoint.le_bot ⟨hmem, p.2.property⟩
      exact Subtype.ext hz
    · intro hp
      change f p.1 + p.2.val ∈ f.range
      rw [hp, ZeroMemClass.coe_zero, add_zero]
      exact f.mem_range_self _
  rw [he]
  exact isClosed_eq continuous_snd continuous_const

end Topological

section Frechet
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
variable [IsUniformAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E]
variable [CompleteSpace E] [FirstCountableTopology E]
variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable [ContinuousSMul ℂ F] [T2Space F] [CompleteSpace F] [FirstCountableTopology F]
variable [PolynormableSpace ℂ F]
variable [Module ℝ F] [IsScalarTower ℝ ℂ F]

omit [ContinuousSMul ℂ E] in
/-- I.6.55, Frechet case: finite-dimensional algebraic cokernel forces closed range. -/
theorem closed_range_frechet (f : E →L[ℂ] F) [FiniteDimensional ℂ (F ⧸ f.range)] :
    IsClosed (f.range : Set F) := by
  obtain ⟨V, hv⟩ := f.range.exists_isCompl
  let : FiniteDimensional ℂ V := (f.range.quotientEquivOfIsCompl V hv).finiteDimensional
  let : CompleteSpace V := V.isComplete_of_finiteDimensional.completeSpace_coe
  let : IsUniformAddGroup V := V.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology V :=
    Topology.IsInducing.firstCountableTopology (f := V.subtype) .subtypeVal
  let : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  let : LocallyConvexSpace ℝ F := (PolynormableSpace.withSeminorms ℂ F).toLocallyConvexSpace
  let : LocallyConvexSpace ℝ V := (PolynormableSpace.withSeminorms ℂ V).toLocallyConvexSpace
  exact closed_range_of_open_coprod f V hv
    (ANNS.FrechetOpen.isOpenMap_frechet ((f.coprod V.subtypeL).restrictScalars ℝ)
      (coprod_surjective f V hv))

omit [ContinuousSMul ℂ E] in
/-- The actual cokernel quotient in I.6.55 is Hausdorff. -/
theorem cokernel_t2_frechet (f : E →L[ℂ] F) [FiniteDimensional ℂ (F ⧸ f.range)] :
    T2Space (F ⧸ f.range) := by
  let := closed_range_frechet f
  infer_instance

end Frechet
end ANNS.FiniteCodimension
