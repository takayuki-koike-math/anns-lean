module

public import ANNS.ChapterIII.NormalCurveCriterion
public import ANNS.ChapterIII.CycleSource

/-! # ANNS III.2.142 via III.2.167. The normalization of any reduced curve supplies the required proper modification -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


variable {T S : LocRingSpC} {Z : Set R.space}

open Dimension IsLocalRing Normalization
variable {x : R.space}

open Reduction LocRingSpC Modification Integration Resolution
attribute [local instance] OpenLift.incl_open

theorem smooth_normal (h : NonSingularAt R x) : NormalPoint R x := by
  obtain ⟨_,hm⟩ := h
  obtain ⟨P,_⟩ := hm.patch
  let _ := P.domain
  let _ := P.factorial
  exact ⟨inferInstance,inferInstance⟩

variable (h : IsComplexSpace R) (hr : ComplexGeometry.Reduced R)

theorem modification : Over (ν h hr) (singular R) := by
  refine ⟨source_complex h hr,h,reduced_space h hr,hr,(finite_map h hr).1,surjective h hr,
    (theorem_2_52 h).2.1,?_,?_⟩
  · rw [singular_eq,compl_compl]
    exact dense_regular h hr
  obtain ⟨e,he⟩ := over_open h hr (U:=smoothOpen R) fun _ hy => smooth_normal hy
  let V := Normalization.preimage h hr (smoothOpen R)
  refine ⟨_,inclusion _ V,OpenLift.incl_open _ _,?_,?_⟩
  · rw [OpenLift.incl_range,singular_eq,compl_compl]
    rfl
  rw [← he]
  have := iso_open e
  exact comp_open _ _

theorem normalization_smooth (hd : ∀ p, localDim R p ≤ 1) :
    IsComplexManifold (space h hr) := by
  apply smooth (source_complex h hr) (normal_space h hr)
  intro y
  exact (FiniteDimension.pointwise (ν h hr) (source_complex h hr) h (finite_map h hr) y).trans
    (hd _)

def source (h : IsComplexSpace R) (ha : AnalyticSubset R Z)
    (hd : ∀ p, localDim (subspace R Z) p ≤ 1) : Source R Z := by
  let hs := (canonical h ha).2.1
  let r := (canonical h ha).2.2.1
  exact ⟨_,ν hs r,normalization_smooth hs r hd,modification hs r⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization