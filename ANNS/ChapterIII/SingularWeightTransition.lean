module

public import ANNS.ChapterIII.SingularRepresentative

/-! # ANNS III.2.112. Exact transition rule of the preferred weights, including points where the value is minus infinity -/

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

variable {u v : X → WithBot ℝ}

theorem RepresentsWeight.shift (hu : h.RepresentsWeight a u) (hv : h.RepresentsWeight b v)
    (ha : x ∈ a.base) (hb : x ∈ b.base) :
    v x = u x + ((h.reference.weight b x - h.reference.weight a x : ℝ) : WithBot ℝ) := by
  let W := a.base ⊓ b.base
  have hx : x ∈ W := ⟨ha,hb⟩
  have hs : (W : Set X) ⊆ a.e.source := fun _ hy ↦ a.source hy.1
  have hu' := hu.coords h a a.admitted (show W ≤ a.base from inf_le_left) hs
  have hv' := hv.coords h b a.admitted (show W ≤ b.base from inf_le_right) hs
  let r := h.reference.weight b - h.reference.weight a
  have hp : Psh (region a.chart W) (Plane.ofReal (r ∘ a.e.symm)) :=
    psh_coords a.admitted (h.reference.shifts_psh a b).1
  have he : v ∘ a.e.symm =ᵐ[MeasureTheory.volume.restrict (region a.chart W : Set _)]
      (u ∘ a.e.symm) + Plane.ofReal (r ∘ a.e.symm) := by
    filter_upwards [hu'.ae,hv'.ae] with z hz hz'
    rw [Pi.add_apply,hz,hz']
    simp only [Plane.ofReal,Function.comp_apply,← WithBot.coe_add,r,Pi.sub_apply,weight]
    congr 1
    ring
  have ht := unique_ae (region a.chart W).isOpen hv'.psh
    (hu'.psh.add hp (region a.chart W).isOpen) he (mem_coords (a.source ha) hx)
  simpa only [Pi.add_apply,Plane.ofReal,Function.comp_apply,a.e.left_inv (a.source ha),
    r,Pi.sub_apply] using ht

theorem RepresentsWeight.transition (hu : h.RepresentsWeight a u) (hv : h.RepresentsWeight b v)
    (ha : x ∈ a.base) (hb : x ∈ b.base) :
    v x = u x + ((-Real.log (‖a.coefficient b 0 0 x‖ ^ 2) : ℝ) : WithBot ℝ) := by
  rw [hu.shift h a b hv ha hb,h.reference.weight_change a b ha hb,sub_right_comm,sub_self,zero_sub]

theorem RepresentsWeight.compat (hu : h.RepresentsWeight a u) (hv : h.RepresentsWeight b v)
    (ha : x ∈ a.base) (hb : x ∈ b.base) : SameAt A x u v := by
  refine ⟨h.reference.weight a - h.reference.weight b,?_⟩
  filter_upwards [a.base.isOpen.mem_nhds ha,b.base.isOpen.mem_nhds hb] with y hy hz
  exact ⟨h.reference.weight_shift b a y ⟨hz,hy⟩,hv.shift h b a hu hz hy⟩

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
