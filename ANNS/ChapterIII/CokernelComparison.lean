module

public import ANNS.ChapterIII.BundleFiber
public import ANNS.ChapterII.TensorStalkExact

/-! # ANNS III.2.13. The quotient comparison on stalks in the sense of II.3.58 -/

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

variable {S : RingedSpace.{0}} {M N : Modules.Mod S} (f : M ⟶ N) (p : S)

theorem exact : Function.Exact (pointMap p f) (pointMap p (cokernel.π f)) :=
  (TensorStalk.exact_iff _).mp (ShortComplex.exact_cokernel f) p

theorem onto : Surjective (pointMap p (cokernel.π f)) :=
  (TensorStalk.epi_iff (cokernel.π f)).mp inferInstance p

theorem kernel : LinearMap.ker (pointMap p (cokernel.π f)) =
    LinearMap.range (pointMap p f) :=
  Submodule.ext (exact f p)

/-- Send the class of a germ to its image under the cokernel projection. -/
def comparison :
    ((stalk N p) ⧸ LinearMap.range (pointMap p f)) ≃ₗ[S.presheaf.stalk p]
      stalk (cokernel f) p :=
  (Submodule.quotEquivOfEq _ _ (kernel f p).symm).trans
    ((pointMap p (cokernel.π f)).quotKerEquivOfSurjective (onto f p))

theorem comparison_mk (u : stalk N p) :
    comparison f p (Submodule.Quotient.mk u) = pointMap p (cokernel.π f) u := by
  rw [comparison,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem zero_of_surjective (h : Surjective (pointMap p f)) :
    Subsingleton (stalk (cokernel f) p) := by
  have zero (z : stalk (cokernel f) p) : z = 0 := by
    obtain ⟨v,rfl⟩ := onto f p z
    exact (exact f p v).mpr (h v)
  exact ⟨fun a b ↦ (zero a).trans (zero b).symm⟩

end QuotientStalk

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
