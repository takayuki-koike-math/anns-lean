module

public import ANNS.ChapterIII.SingularWeightCoordinates

/-! # ANNS III.2.112. Curvature as an actual coefficient current and the split into smooth and singular terms -/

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

def curvature : CoeffCurrent a.domain :=
  hessianCurrent a.domain (h.weight a ∘ a.e.symm)

theorem curvature_decomposition :
    h.curvature a = (ofSmooth h.reference).curvature a +
      hessianCurrent a.domain (h.correction ∘ a.e.symm) := by
  rw [curvature,curvature,smooth_weight,add_comm]
  exact hessian_L1_add (h.integrable a)
    ((h.reference.smooth_weight a).continuousOn.locallyIntegrableOn a.domain.isOpen.measurableSet)

theorem Equivalent.curvature_eq {h k : L.SingularMetric} (he : h.Equivalent k) :
    h.curvature a = k.curvature a :=
  hessian_L1_congr (h.local_L1 a) (k.local_L1 a) (he a)

def curvatureClass (a : L.Display) : AlmostEverywhere L → CoeffCurrent a.domain :=
  Quotient.lift (fun h : L.SingularMetric ↦ h.curvature a)
    (fun _ _ he ↦ Equivalent.curvature_eq a he)

theorem rebase_curvature (g : L.Metric) : (h.rebase g).curvature a = h.curvature a :=
  (h.rebase_equivalent g).curvature_eq a

def localCurvature (c : Chart X) (U : Opens X) : CoeffCurrent (region c U) :=
  hessianCurrent (region c U) (h.weight a ∘ c.e.symm)

theorem restrict_curvature (hu : U ≤ a.base) :
    PotentialCurrent.restrict (region_le a.chart hu) (h.curvature a) =
      h.localCurvature a a.chart U := restrict_L1 _ (h.local_L1 a)

theorem localCurvature_mono (hc : A.Admits c) (hu : U ≤ a.base) (hw : W ≤ U) :
    PotentialCurrent.restrict (region_le c hw) (h.localCurvature a c U) =
      h.localCurvature a c W := restrict_L1 _ (h.L1_coordinates a hc hu)

theorem localCurvature_frame (hc : A.Admits c) (hu : U ≤ a.base) (hv : U ≤ b.base) :
    h.localCurvature a c U = h.localCurvature b c U := by
  have hi := h.L1_coordinates a hc hu
  have hj := h.L1_coordinates b hc hv
  have hd (d e : L.Display) (he : U ≤ d.base) (hf : U ≤ e.base) :
      Psh (region c U) (Plane.ofReal ((h.weight e ∘ c.e.symm) - (h.weight d ∘ c.e.symm))) := by
    have hr : A.PshOn (Plane.ofReal (h.reference.weight e - h.reference.weight d)) U :=
      fun x hx ↦ (h.reference.shifts_psh d e).1 x ⟨he hx,hf hx⟩
    have hh : Plane.ofReal ((h.weight e ∘ c.e.symm) - (h.weight d ∘ c.e.symm)) =
        Plane.ofReal (h.reference.weight e - h.reference.weight d) ∘ c.e.symm := by
      funext z
      simp only [Plane.ofReal,Pi.sub_apply,Function.comp_apply,weight,add_sub_add_left_eq_sub]
    rw [hh]
    exact psh_coords hc hr
  exact (hessian_eq_iff hi hj).mpr
    ⟨(weak_iff (hi.sub hj)).mpr ⟨_,hd b a hv hu,EventuallyEq.rfl⟩,
     (weak_iff (hj.sub hi)).mpr ⟨_,hd a b hu hv,EventuallyEq.rfl⟩⟩

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
