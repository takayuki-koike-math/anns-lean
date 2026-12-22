module

public import ANNS.ChapterIII.GradientCurveGerm
public import ANNS.ChapterIII.NormalCurveSource
public import ANNS.ChapterIII.OkaAnalyticSpace

/-! # ANNS III.2.57. Lifting a germ noncontainment to a smooth point on a normalization. -/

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

theorem closed_lift {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {A B : Set X} {x : X}
    (hc : IsClosedMap f) (hr : range f = A) (hx : x ∈ closure (A \ B)) :
    ∃ y : Y, f y = x ∧ y ∈ closure {z | f z ∉ B} := by
  have he : A \ B ⊆ f '' closure {z | f z ∉ B} := by
    rintro x ⟨h,h'⟩
    obtain ⟨y,rfl⟩ := (show x ∈ range f from hr.symm ▸ h)
    exact ⟨y,subset_closure h',rfl⟩
  obtain ⟨y,hy,h⟩ := closure_minimal he (hc _ isClosed_closure) hx
  exact ⟨y,h,hy⟩

theorem normalized_point (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hd : ofGerm R x (setGerm R x A) ≤ 1) (hx : x ∈ closure (A \ B)) :
    ∃ (Y : LocRingSpC) (y : Y.space) (F : Y ⟶ R), F.val.base y = x ∧
      NonSingularAt Y y ∧ (∀ z, F.val.base z ∈ A) ∧ y ∈ closure {z | F.val.base z ∉ B} := by
  let J := vanishing R A
  let s := (canonical h ha).2.1
  let r := (canonical h ha).2.2.1
  let f := ν s r
  let F := f ≫ J.inclusionMap
  have hr : range F.val.base = A := by
    change range (J.inclusionMap.val.base ∘ f.val.base) = A
    rw [Set.range_comp,(Normalization.surjective s r).range_eq,image_univ,
      J.inclusion_range]
    exact support_vanishing ha
  have hc : IsClosedMap F.val.base :=
    J.inclusion_closed.isClosedMap.comp (finite_map s r).1.isClosedMap
  obtain ⟨y,he,hy⟩ := closed_lift hc hr hx
  refine ⟨_,y,F,he,CurveNormalization.smooth_point (source_complex s r)
    (normal_space s r y) ?_,fun z => hr.le (mem_range_self z),hy⟩
  apply (FiniteDimension.pointwise f (source_complex s r) s (finite_map s r) y).trans
  rw [closed_germ]
  change ofGerm R (F.val.base y) (setGerm R (F.val.base y) A) ≤ 1
  rwa [he]

/-- Local curve selection on a possibly singular or nonreduced complex space.
    The smooth source can have dimension zero or one at the distinguished point. -/
theorem smooth_witness (h : IsComplexSpace R) (ha : Analytic R x (setGerm R x A))
    (hb : Analytic R x (setGerm R x B)) (hx : x ∈ B) (hd : x ∈ closure (A \ B)) :
    ∃ (Y : LocRingSpC) (y : Y.space) (F : Y ⟶ R), F.val.base y = x ∧
      NonSingularAt Y y ∧ (∀ z, F.val.base z ∈ A) ∧ y ∈ closure {z | F.val.base z ∉ B} := by
  obtain ⟨D,hda,_,hdim,hsub,hcl⟩ := curve_germ h ha hb hx hd
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp (hda.near.and hsub)
  let U : Opens R.space := ⟨V,ho⟩
  let i := LocRingSpC.inclusion R U
  let z : (R.restrict U).space := ⟨x,hxV⟩
  have hr : IsComplexSpace (R.restrict U) :=
    OkaSpace.complex (Oka.Grauert.AnalyticSpace.OpenPart.space (X := OkaSpace.analytic h) U)
  have he : AnalyticSubset (R.restrict U) (i.val.base ⁻¹' D) :=
    analytic_all.mpr fun w => Analytic.preimage i (hV w.property).1
  have hn : z ∈ closure ((i.val.base ⁻¹' D) \ (i.val.base ⁻¹' B)) :=
    (closure_diff_iff (R := R.restrict U)).mpr
      (mt (open_le i z D B).mpr ((closure_diff_iff (R := R)).mp hcl))
  obtain ⟨Y,y,F,hy,hm,hf,hw⟩ := normalized_point hr he
    ((open_dimension i z D).symm.le.trans hdim) hn
  refine ⟨Y,y,F ≫ i,congrArg i.val.base hy,hm,?_,hw⟩
  exact fun t => (hV (F.val.base t).property).2 (hf t)

end ANNS.ChapterIII.GradientGraph


