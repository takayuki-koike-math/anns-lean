module

public import ANNS.ChapterIII.DisplayVolumeMeasure

/-! # ANNS III.2.112. Transferring null sets, measurability and representatives to the global volume measure -/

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

theorem display_ac (a : P.Display) :
    ((dV g).restrict (a.base : Set X)).map a.e ≪
      MeasureTheory.volume.restrict (a.domain : Set _) := by
  rw [map_display]
  exact (withDensity_absolutelyContinuous _ _).restrict _

theorem display_ae (a : P.Display) {p : X → Prop}
    (hp : ∀ᵐ z ∂MeasureTheory.volume.restrict (a.domain : Set _),p (a.e.symm z)) :
    ∀ᵐ x ∂(dV g).restrict (a.base : Set X),p x := by
  have hf := (a.e.continuousOn.mono (t := (a.base : Set X))
    (fun _ hx ↦ a.source hx)).aemeasurable (μ := dV g) a.base.isOpen.measurableSet
  have hh := ae_of_ae_map hf ((display_ac g a).ae_le hp)
  filter_upwards [hh,ae_restrict_mem a.base.isOpen.measurableSet] with x hx hm
  simpa only [a.e.left_inv (a.source hm)] using hx

theorem display_measurable (a : P.Display) {B : Type*} [MeasurableSpace B] {f : X → B}
    (hf : AEMeasurable (f ∘ a.e.symm) (MeasureTheory.volume.restrict (a.domain : Set _))) :
    AEMeasurable f ((dV g).restrict (a.base : Set X)) := by
  have he := (a.e.continuousOn.mono (t := (a.base : Set X))
    (fun _ hx ↦ a.source hx)).aemeasurable (μ := dV g) a.base.isOpen.measurableSet
  apply ((hf.mono_ac (display_ac g a)).comp_aemeasurable he).congr
  filter_upwards [ae_restrict_mem a.base.isOpen.measurableSet] with x hx
  simp only [Function.comp_apply,a.e.left_inv (a.source hx)]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
