module

public import ANNS.ChapterIII.CompactDolbeaultEstimate

/-! # ANNS III.2.119. Vanishing in degrees above the complex dimension, including dimension zero -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open Dolbeault

theorem form_excess (b : A.Pure n) (he : n < p ∨ n < q) (v : P.Form U p q) : v = 0 := by
  apply P.asMixed_injective
  rw [map_zero]
  exact degree_vanish b v.property.2 he

theorem dol_excess (b : A.Pure n) (he : n < p ∨ n < q) :
    Subsingleton (Dol P p q) := by
  have e : ∀ v : Dol P p q,v = 0 := by
    intro v
    refine Quotient.inductionOn v ?_
    intro z
    have hz : z = 0 := Subtype.ext (form_excess b he z.val)
    rw [hz]
    rfl
  exact ⟨fun x y ↦ (e x).trans (e y).symm⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
