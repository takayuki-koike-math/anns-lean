module

public import ANNS.ChapterIII.CoordinateBundle
public import ANNS.ChapterIII.HolomorphicNative
public import ANNS.ChapterII.GeometricDescentGlobalOperators

/-! # ANNS III.2.13. Hom on actual fiberwise linear maps, in the matrix ordering of II.3.103 -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

namespace HomBundle

/-- The source index is the first index of the product enumeration. -/
def pack (r s : ℕ) : (H r →L[ℂ] H s) ≃L[ℂ] H (r*s) :=
  operatorCoordinates (ContinuousLinearEquiv.refl ℂ (H r)) (ContinuousLinearEquiv.refl ℂ (H s))

theorem pack_apply (L : H r →L[ℂ] H s) (v : H r) :
    asMatrix (pack r s L) *ᵥ v = L v :=
  operatorCoordinates_apply (ContinuousLinearEquiv.refl ℂ (H r))
    (ContinuousLinearEquiv.refl ℂ (H s)) L v

def express (i : P.I) (j : Q.I) (x : X) :
    (V x →ₗ[ℂ] W x) →ₗ[ℂ] (H r →L[ℂ] H s) where
  toFun a := ((Q.read j x).comp (a.comp (P.write i x))).toContinuousLinearMap
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ map_add (Q.read j x) _ _
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ map_smul (Q.read j x) _ _

theorem express_apply (i : P.I) (j : Q.I) (a : V x →ₗ[ℂ] W x) (v : H r) :
    express P Q i j x a v = Q.read j x (a (P.write i x v)) := rfl

def restore (i : P.I) (j : Q.I) (x : X) :
    (H r →L[ℂ] H s) →ₗ[ℂ] (V x →ₗ[ℂ] W x) where
  toFun L := (Q.write j x).comp (L.toLinearMap.comp (P.read i x))
  map_add' _ _ := LinearMap.ext fun _ ↦ map_add (Q.write j x) _ _
  map_smul' _ _ := LinearMap.ext fun _ ↦ map_smul (Q.write j x) _ _

theorem restore_apply (i : P.I) (j : Q.I) (L : H r →L[ℂ] H s) (v : V x) :
    restore P Q i j x L v = Q.write j x (L (P.read i x v)) := rfl

theorem restore_express {i : P.I} {j : Q.I} (hi : x ∈ P.U i) (hj : x ∈ Q.U j)
    (a : V x →ₗ[ℂ] W x) :
    restore P Q i j x (express P Q i j x a) = a := by
  apply LinearMap.ext
  intro v
  rw [restore_apply,express_apply,Q.write_read hj,P.write_read hi]

theorem express_restore {i : P.I} {j : Q.I} (hi : x ∈ P.U i) (hj : x ∈ Q.U j)
    (L : H r →L[ℂ] H s) :
    express P Q i j x (restore P Q i j x L) = L := by
  apply ContinuousLinearMap.ext
  intro v
  rw [express_apply,restore_apply,Q.read_write hj,P.read_write hi]

end HomBundle

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
