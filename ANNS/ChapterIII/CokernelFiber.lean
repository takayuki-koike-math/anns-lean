module

public import ANNS.ChapterIII.CokernelResidue
public import ANNS.ChapterII.PointFiberDimension

/-! # ANNS III.2.13. Identification of the special fiber of a residue cokernel -/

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

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

open Modules Descent Twist.LocalCoordinates TensorStalk

namespace QuotientStalk

attribute [local instance] PointFiber.fiberModule

variable {S : LocRingSpC} {M N : Modules.Mod S.space.toRingedSpace} (p : S.space) (f : M ⟶ N)

theorem killed (h : IsResidue (S := S) p f) :
    IsLocalRing.maximalIdeal (S.space.presheaf.stalk p) •
      (⊤ : Submodule (S.space.presheaf.stalk p) (stalk (cokernel f) p)) = ⊥ := by
  apply bot_unique
  apply Submodule.smul_le.mpr
  intro a ha v _
  obtain ⟨w,rfl⟩ := onto f p v
  rw [← map_smul,Submodule.mem_bot]
  apply (exact f p _).mpr
  exact (h _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top)

def fiber (h : IsResidue (S := S) p f) :
    PointFiber.fiber S p N ≃ₗ[ℂ] PointFiber.fiber S p (cokernel f) := by
  let F := PointFiber.fiberMap (S := S) p (cokernel.π f)
  apply LinearEquiv.ofBijective F
  constructor
  · apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    unfold F at hv
    rw [PointFiber.fiberMap_mk] at hv
    have he := (Submodule.Quotient.mk_eq_zero _).mp hv
    rw [killed p f h,Submodule.mem_bot] at he
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((h _).mp ((exact f p _).mp he))
  · intro v
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨u,rfl⟩ := onto f p w
    exact ⟨Submodule.Quotient.mk u,PointFiber.fiberMap_mk p _ _⟩

theorem zero_fiber (h : Surjective (pointMap p f)) :
    Subsingleton (PointFiber.fiber S p (cokernel f)) := by
  let := zero_of_surjective f p h
  exact (Submodule.Quotient.mk_surjective _).subsingleton

end QuotientStalk

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
