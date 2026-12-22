module

public import ANNS.ChapterIII.SingularCurvature

/-! # ANNS III.2.112. Gluing on overlaps by the actual pullback of coefficient currents -/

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

variable {e e' : OpenPartialHomeomorph X (H n)}

theorem localCurvature_change (ha : A.Admits ⟨n,e⟩) (hb : A.Admits ⟨n,e'⟩)
    (hs : (U : Set X) ⊆ e.source) (ht : (U : Set X) ⊆ e'.source)
    (hu : U ≤ a.base) (hv : U ≤ b.base) :
    h.localCurvature a ⟨n,e⟩ U = Bidegree.pullCurrent (Atlas.Potential.change ha hb hs ht)
      (h.localCurvature b ⟨n,e'⟩ U) := by
  let g := (h.weight b ∘ e'.symm) ∘ (e' ∘ e.symm)
  have he : EqOn g (h.weight b ∘ e.symm) (region ⟨n,e⟩ U) := by
    intro z hz
    simp only [g,Function.comp_apply,e'.left_inv (ht hz.2)]
  have hi := h.L1_coordinates b ha hv
  have hj : L1 (region ⟨n,e⟩ U) g := hi.congr ((ae_restrict_mem (region ⟨n,e⟩ U).isOpen.measurableSet).mono (fun _ hz ↦ he.symm hz))
  rw [h.localCurvature_frame a b ha hu hv,localCurvature,localCurvature,
    change_L1 _ (h.L1_coordinates b hb hv) hj]
  exact hessian_L1_congr hi hj ((ae_restrict_mem (region ⟨n,e⟩ U).isOpen.measurableSet).mono (fun _ hz ↦ he.symm hz))

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
