module

public import ANNS.ChapterIII.SerreNonmeagreLifts

/-! # ANNS III.2.132. Lifting a precompact Banach family in the target. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 290000
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
variable {B : Type} [SeminormedAddCommGroup B] [T2Space B] [NormedSpace ℂ B] [CompleteSpace B]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [T2Space Z]

/-- Pull a Banach parameter back to a single source stage, with the graph topology. -/
theorem lift_graph (a : E →L[ℂ] Z) (g : B →L[ℂ] Z)
    (m : ¬ IsMeagre (g ⁻¹' range a)) {K : Set B} (t : TotallyBounded K) :
    ∃ L : Set E, IsVonNBounded ℂ L ∧ g '' K ⊆ a '' L := by
  let f := ContinuousLinearMap.fst ℂ B E
  let e := ContinuousLinearMap.snd ℂ B E
  let d := g.comp f - a.comp e
  let S := d.ker
  let π : S →L[ℂ] B := f.comp S.subtypeL
  let σ : S →L[ℂ] E := e.comp S.subtypeL
  have eq (z : S) : a (σ z) = g (π z) := (sub_eq_zero.mp
    (show g (π z) - a (σ z) = 0 from z.property)).symm
  have hs : ¬ IsMeagre (range π) := by
    intro h
    apply m
    apply h.mono
    rintro x ⟨y,hy⟩
    exact ⟨⟨(x,y),show g x - a y = 0 from sub_eq_zero.mpr hy.symm⟩,rfl⟩
  let : CompleteSpace S := d.isClosed_ker.isComplete.completeSpace_coe
  let : IsUniformAddGroup S := S.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology S :=
    Topology.IsInducing.firstCountableTopology (f := S.subtype) .subtypeVal
  obtain ⟨D,hD,c⟩ := lift_of_nonmeagre π hs K t
  refine ⟨σ '' D,(hD.isVonNBounded ℂ).image σ,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,rfl⟩ := c hx
  exact ⟨_,mem_image_of_mem σ hz,eq z⟩

end ANNS.ChapterIII.SupportDuality

