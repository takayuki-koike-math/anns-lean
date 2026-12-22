module

public import ANNS.ChapterIII.GradientCurveLift
public import ANNS.ChapterIII.StrictAnalytic

/-! # ANNS III.2.57. Local analyticity of the closure of a difference of analytic sets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open Set Filter Function
open scoped Topology Manifold ContDiff Classical ENNReal 
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ComplexGeometry.AnalyticGeometry AnalyticGeometry.Branches
open AnalyticGeometry.Dimension LocRingSpC
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {A B D : Set R.space} {n m : ℕ}

open AnalyticGeometry.Normalization AnalyticGeometry.Reduction
attribute [local instance] OpenLift.incl_open

theorem analytic_of_open (h : IsComplexSpace T) (hr : IsComplexSpace R)
    (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val] {S : Set T.space}
    (ha : Analytic R x (setGerm R x (i.val.base ⁻¹' S))) :
    Analytic T (i.val.base x) (setGerm T (i.val.base x) S) := by
  let z := i.val.base x
  obtain ⟨D,he⟩ := representative (zeroGerm h (germIdeal T z (setGerm T z S)))
  have hd : Analytic T z (setGerm T z D) := he.symm ▸ zero_analytic _ _
  have hi : germIdeal T z (setGerm T z D) = germIdeal T z (setGerm T z S) := by
    rw [he,theorem_2_37,(Branches.germ_radical _).radical]
  have ht : setGerm T z D ≤ setGerm T z S := by
    apply (open_le i x D S).mpr
    apply (Branches.reverse hr ha).mpr
    exact ((map_open i S x).symm.trans ((congrArg (Ideal.map (LocalCoordinates.localMap i x))
      hi.symm).trans (map_open i D x))).le
  have e : setGerm T z D = setGerm T z S :=
    ht.antisymm ((Branches.reverse h hd).mpr hi.le)
  exact e ▸ hd

theorem difference (h : IsComplexSpace R) (ha : Analytic R x (setGerm R x A))
    (hb : Analytic R x (setGerm R x B)) :
    Analytic R x (setGerm R x (closure (A \ B))) := by
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp (ha.near.and hb.near)
  let U : Opens R.space := ⟨V,ho⟩
  let i := LocRingSpC.inclusion R U
  let z : (R.restrict U).space := ⟨x,hxV⟩
  have hr : IsComplexSpace (R.restrict U) :=
    OkaSpace.complex (Oka.Grauert.AnalyticSpace.OpenPart.space (X := OkaSpace.analytic h) U)
  have he : AnalyticSubset (R.restrict U) (i.val.base ⁻¹' A) :=
    analytic_all.mpr fun w => Analytic.preimage i (hV w.property).1
  have hf : AnalyticSubset (R.restrict U) (i.val.base ⁻¹' B) :=
    analytic_all.mpr fun w => Analytic.preimage i (hV w.property).2
  apply analytic_of_open h hr i (x := z) (S := closure (A \ B))
  have hi : IsOpenMap i.val.base := ho.isOpenMap_subtypeVal
  rw [hi.preimage_closure_eq_closure_preimage i.val.base.hom.continuous]
  exact Branches.analytic_germ (Modification.closure_complement hr hf he).2 z

end ANNS.ChapterIII.GradientGraph

