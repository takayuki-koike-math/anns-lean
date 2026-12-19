module

public import ANNS.ChapterIII.SingularWeightCoordinates

/-! # ANNS III.2.112. The null-set convention for an atlas does not depend on the chart -/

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

open Bidegree.WithFrame.Connection

open MeasureTheory Plurisubharmonic
open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} 
namespace SingularMetric

variable (h : L.SingularMetric) (a b : L.Display)


open Plurisubharmonic.PotentialCurrent Plurisubharmonic.Representation
open Atlas.Potential
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)
variable {U W : Opens X} {c : Chart X}
set_option backward.defeqAttrib.useBackward true

variable {c' : Chart X}

/-- Transport a local a.e. assertion through the overlap map. A nonempty
overlap forces equality of the dimensions. -/
theorem ae_change (ha : A.Admits c) (hb : A.Admits c')
    (hs : (U : Set X) ⊆ c.e.source) (ht : (U : Set X) ⊆ c'.e.source)
    {p : X → Prop}
    (he : ∀ᵐ z ∂MeasureTheory.volume.restrict (region c U : Set _),p (c.e.symm z)) :
    ∀ᵐ z ∂MeasureTheory.volume.restrict (region c' U : Set _),p (c'.e.symm z) := by
  by_cases hh : (U : Set X).Nonempty
  case neg =>
    filter_upwards [ae_restrict_mem (region c' U).isOpen.measurableSet] with z hz
    exact (hh ⟨_,hz.2⟩).elim
  obtain ⟨x,hx⟩ := hh
  have hd := (Atlas.dim_eq ha (hs hx)).symm.trans (Atlas.dim_eq hb (ht hx))
  obtain ⟨d,e⟩ := c
  obtain ⟨d',e'⟩ := c'
  change d = d' at hd
  subst d'
  have hch := Atlas.Potential.change ha hb hs ht
  rw [ae_iff,Measure.restrict_apply' (region ⟨d,e⟩ U).isOpen.measurableSet] at he
  rw [ae_iff,Measure.restrict_apply' (region ⟨d,e'⟩ U).isOpen.measurableSet]
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    MeasureTheory.volume (f := e' ∘ e.symm)
    (s := {z | ¬ p (e.symm z)} ∩ (region ⟨d,e⟩ U : Set _)) (fun z hz ↦
      ((hch.forward _ hz.2).differentiableAt.restrictScalars ℝ).differentiableWithinAt) he)
  rintro z ⟨hz,hu⟩
  refine ⟨e (e'.symm z),⟨?_,hch.symm.map hu⟩,hch.right hu⟩
  change ¬p (e.symm (e (e'.symm z)))
  rwa [e.left_inv (hs hu.2)]

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
