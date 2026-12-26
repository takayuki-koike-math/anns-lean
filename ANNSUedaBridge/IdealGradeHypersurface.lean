module

public import ANNSUedaBridge.IdealGradeTensor
public import ANNS.ChapterIII.AdjunctionClosed

/-!
# ANNS IV.2.6 in codimension one

For the ideal of a closed hypersurface, the degree-n module is a line
module and is isomorphic to the n-th tensor power of the conormal sheaf.
The submanifold formulation allows arbitrary ambient dimension.
-/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.SteinLimit.IdealGrade

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change
open JetStage FormalSpace.Completed
open FormalModules Cartier Cartier.Twist Descent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option Elab.async false

variable {R : LocRingSpC}

open AnalyticGeometry.Codimension
variable {Z : Set R.space}

/-- The hypersurface model has the reduced vanishing ideal as its mark. -/
abbrev hypersurfaceModel (h : Hypersurface R Z) : ANM :=
  ⟨R,example_2_31_i h.1,Components.manifold_reduced h.1,
    vanishing R Z,theorem_2_163 (example_2_31_i h.1) h.2.1⟩

theorem hypersurface_pieces (h : Hypersurface R Z) (n : ℕ) :
    Modules.Invertible (degree (hypersurfaceModel h) n) ∧
    Nonempty (degree (hypersurfaceModel h) n ≅
      tensorPower (normalDual (hypersurfaceModel h)) n) := by
  have a : Modules.Invertible (hypersurfaceModel h).I.asModule :=
    Resolution.invertible_hypersurface h
  exact ⟨degreeInvertible (A := hypersurfaceModel h) a n,
    degreeTensor (A := hypersurfaceModel h) a n⟩

section Submanifold

open Dimension SmoothLocus
variable {X : TopCat.{0}} {C : ComplexGeometry.Atlas X}
    {Y : Set X} (j : IsSubmanifold C Y) {d : ℕ}

/-- Local dimension read in the atlas on the submanifold. -/
theorem smoothAt (b : j.atlas.Pure d) {x : X} (hx : x ∈ Y) :
    SmoothLocus.At C.object Y x d := by
  unfold SmoothLocus.At
  rw [atlas_vanishing]
  let z : Y := ⟨x,hx⟩
  have hm : ModeledAt j.atlas.object z d := j.atlas.pure_iff.mpr b z
  exact ⟨⟨x,(Atlas.vanishing_support j.analytic).ge hx⟩,rfl,
    hm.ofIsoAt j.closedIso (Subtype.ext (j.closedIso_base z))⟩

variable [T2Space X] [SecondCountableTopology X]
    (a : C.Pure (d+1)) (b : j.atlas.Pure d)

include a b in
theorem isHypersurface : Hypersurface C.object Y := by
  refine ⟨C.manifold,(AnalyticGeometry.atlas_iff C).mpr j.analytic,fun x hx => ?_⟩
  exact (atPoint_eq (Dimension.smooth (C.pure_iff.mpr a x))
    (smoothAt j b hx).dimension).trans (Nat.add_sub_cancel_left d 1)

/-- The submanifold model in the notation of IV.2.6. -/
abbrev submodel : ANM :=
  ⟨C.object,example_2_31_i C.manifold,Components.manifold_reduced C.manifold,
    C.vanishing Y,Atlas.vanishing_coherent j.analytic⟩

include a b in
theorem submodel_invertible : Modules.Invertible (submodel j).I.asModule := by
  have h := Resolution.invertible_hypersurface (isHypersurface j a b)
  rw [atlas_vanishing] at h
  exact h

include a b in
/-- Equation (281) for codimension one, using tensor powers of a line. -/
theorem example_2_6_hypersurface (n : ℕ) :
    Modules.Invertible (degree (submodel j) n) ∧
    Nonempty (degree (submodel j) n ≅ tensorPower (normalDual (submodel j)) n) :=
  ⟨degreeInvertible (A := submodel j) (submodel_invertible j a b) n,
    degreeTensor (A := submodel j) (submodel_invertible j a b) n⟩

end Submanifold

end ANNS.ChapterIV.SteinLimit.IdealGrade
