module

public import ANNS.ChapterIII.BlowupTangent
public import ANNS.ChapterIII.NativeComplexDerivative

/-! # ANNS III.2.15. The actual mathlib tangent fiber and the holomorphic exceptional divisor. -/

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

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

variable [T1Space X]

variable (h : A.Pure (n+1))

/-- Use the norm in the atlas chart at the single base point only. No norm
or metric on the tangent bundle is part of the statement. -/
def tangentHomeo (h : A.Pure (n+1)) (p : X) :
    letI := h.charted
    (ℙ ℂ (TangentSpace 𝓘(ℂ,H (n+1)) p)) ≃ₜ Direction n := by
  letI := h.charted
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℂ,H (n+1)) p) :=
    inferInstanceAs (NormedAddCommGroup (H (n+1)))
  letI : NormedSpace ℂ (TangentSpace 𝓘(ℂ,H (n+1)) p) :=
    inferInstanceAs (NormedSpace ℂ (H (n+1)))
  exact ANNS.Projective.congr (tangentSpaceCastModel 𝓘(ℂ,H (n+1)) p)

def tangentAtlas (h : A.Pure (n+1)) (p : X) :=
  letI := h.charted
  Lift.atlas (ProjectiveAtlas.standard n) (tangentHomeo h p).isLocalHomeomorph

def tangentModel (h : A.Pure (n+1)) (p : X) :
    letI := h.charted
    (tangentAtlas h p).Biholo (ProjectiveAtlas.standard n) := by
  letI := h.charted
  let e := tangentHomeo h p
  refine ⟨e.toEquiv,Lift.projection _ e.isLocalHomeomorph,fun l ↦ ?_⟩
  exact Lift.lift _ e.isLocalHomeomorph e.symm.continuous.continuousAt
    ((identity _ l).congr (Eventually.of_forall fun v ↦ (e.apply_symm_apply v).symm))

def nativeIso : letI := h.charted
    (tangentAtlas h p).Biholo c.hypersurface.atlas :=
  letI := h.charted
  (tangentModel h p).trans
    (c.tangentIso ⟨n+1,h.coord p⟩ (h.admitted p) (h.mem p) (basis n))

theorem native_natural (d : Center A p n) : letI := h.charted
    ∀ l, (c.compare d).e ((c.nativeIso h).e l).val = ((d.nativeIso h).e l).val :=
  letI := h.charted
  fun l ↦ c.tangent_natural d ⟨n+1,h.coord p⟩ (h.admitted p) (h.mem p)
    (basis n) (tangentHomeo h p l)

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
