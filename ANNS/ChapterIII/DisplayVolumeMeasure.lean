module

public import ANNS.ChapterIII.WeightedTopPairing

/-! # ANNS III.2.112. Coordinate null sets and the Hermitian volume measure on an arbitrary frame domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

set_option maxRecDepth 4096
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem map_display (a : P.Display) :
    ((dV g).restrict (a.base : Set X)).map a.e =
      (weighted g a.e).restrict (a.domain : Set _) := by
  ext S hS
  have hs := a.base.isOpen.measurableSet
  have he : (a.base : Set X) ⊆ a.e.source := fun _ hz ↦ a.source hz
  have ht : ContinuousOn a.e a.base := a.e.continuousOn.mono he
  have hm : MeasurableSet (a.e ⁻¹' S ∩ (a.base : Set X)) := by
    have hd : MeasurableSet (((a.base : Set X).domRestrict a.e) ⁻¹' S) :=
      (continuousOn_iff_continuous_domRestrict.mp ht).measurable hS
    convert (MeasurableEmbedding.subtypeVal hs).measurableSet_image' hd using 1
    ext x
    refine ⟨fun hx ↦ ⟨⟨x,hx.2⟩,hx.1,rfl⟩,?_⟩
    rintro ⟨p,hp,rfl⟩
    exact ⟨hp,p.property⟩
  rw [Measure.map_apply_of_aemeasurable (ht.aemeasurable hs) hS,
    Measure.restrict_apply' hs,dV_spec g a.admitted hm (inter_subset_right.trans he),
    patch_apply _ _ hm,inter_eq_self_of_subset_left (inter_subset_right.trans he),
    Measure.restrict_apply hS]
  congr 1
  ext z
  constructor
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨hx,a.to_domain hy⟩
  intro hz
  have hz' := a.e.right_inv hz.2.1
  exact ⟨a.e.symm z,⟨show a.e (a.e.symm z) ∈ S by rw [hz']; exact hz.1,hz.2.2⟩,hz'⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
