module

public import ANNS.ChapterIII.AdjunctionDisplay

/-! # ANNS III.2.145 and Exercise III.3(i). Holomorphic pullback agrees with inverse image in the Picard group -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line Intersection
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open OrderedCech.TopologicalComparison
variable (L : HolBundle.Object A 1) (f : B.Regular A F)

open Cartier.Pullback
abbrev unitMap : A.units ⟶ (BaseMap.push (base f)).obj B.units :=
  FramePullback.onUnits (ringed (Atlas.morphism f))

theorem pull_coeff :
    BaseMap.onC (base f) (unitMap f) (charts L) 1 (pulled L (ambient L)) =
      pulled (L.data.pullObject f) (inverse L f) := by
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext u; fin_cases u <;> rfl⟩
  apply readUnit_ext
  intro y
  have e : readUnit (A:=B) (BaseMap.onC (base f) (unitMap f) (charts L) 1
      (pulled L (ambient L)) ![i,j]) y =
      readUnit (A:=A) (pulled L (ambient L) ![i,j]) ⟨F y.val,fun k => y.property k⟩ := rfl
  rw [e,pulled_value,pulled_value]
  exact (entry L f i j y.val (y.property 0) (y.property 1)).symm

theorem pull_class :
    restrictLine (Atlas.morphism f) (Line.cl L) = Line.cl (L.data.pullObject f) := by
  apply (remark_3_104 _).injective
  rw [restrictLine,FramePullback.natural]
  change BaseMap.pullGlobal (base f) (unitMap f) 1 (cechIso A (bundleClass L)) =
    cechIso B (bundleClass (L.data.pullObject f))
  rw [pulled_cech L (ambient L) (covers L),BaseMap.pullGlobal_leg,BaseMap.cl_onC,
    pulled_cech (L.data.pullObject f) (inverse L f) (BaseMap.cover (base f) (covers L))]
  exact congrArg _ (by congr 1;exact pull_coeff L f)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction