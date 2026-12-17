module

public import ANNS.ChapterIII.CoordinateBundle
public import ANNS.ChapterII.GeometricDescentDualCoordinates

/-! # ANNS III.2.12–14. Linear duals of the given fibers in a holomorphic frame. -/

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

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

namespace Dual

def pack (r : ℕ) : (H r →L[ℂ] ℂ) ≃L[ℂ] H r :=
  dualCoordinates (ContinuousLinearEquiv.refl ℂ (H r))

theorem pack_apply (a : H r →L[ℂ] ℂ) (v : H r) :
    pack r a ⬝ᵥ v = a v :=
  dualCoordinates_pair (ContinuousLinearEquiv.refl ℂ (H r)) a v

def express (i : P.I) (x : X) : Module.Dual ℂ (V x) →ₗ[ℂ] (H r →L[ℂ] ℂ) where
  toFun a := (a.comp (P.write i x)).toContinuousLinearMap
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ rfl

theorem express_apply (i : P.I) (a : Module.Dual ℂ (V x)) (v : H r) :
    express P i x a v = a (P.write i x v) := rfl

def restore (i : P.I) (x : X) : (H r →L[ℂ] ℂ) →ₗ[ℂ] Module.Dual ℂ (V x) where
  toFun L := L.toLinearMap.comp (P.read i x)
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

theorem restore_apply (i : P.I) (a : H r →L[ℂ] ℂ) (v : V x) :
    restore P i x a v = a (P.read i x v) := rfl

variable {i j : P.I}

theorem left (hi : x ∈ P.U i) (a : Module.Dual ℂ (V x)) :
    restore P i x (express P i x a) = a := by
  apply LinearMap.ext
  intro v
  rw [restore_apply,express_apply,P.write_read hi]

theorem right (hi : x ∈ P.U i) (a : H r →L[ℂ] ℂ) :
    express P i x (restore P i x a) = a := by
  apply ContinuousLinearMap.ext
  intro v
  rw [express_apply,restore_apply,P.read_write hi]

end Dual

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
