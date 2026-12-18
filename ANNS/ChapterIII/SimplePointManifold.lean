module

public import ANNS.ChapterIII.TransportModeledAt
public import ANNS.ChapterIII.DoublePointStalk

/-! # ANNS III.2.31(ii). The simple point has complex dimension zero -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

def pointFrame (p : ({0} : Set ℂ)) : Slice.Frame line p 0 1 where
  e := lineHomeo.toOpenPartialHomeomorph
  admitted := line.admits_chart p.val
  mem := mem_univ _
  zero := funext fun _ ↦ (show p.val = (0:ℂ) from p.property)
  locus := fun _ _ ↦ ⟨fun hz ↦ funext fun _ ↦ hz,fun h ↦ congrFun h 0⟩

theorem submanifold : IsSubmanifold line ({0} : Set ℂ) :=
  ⟨isClosed_singleton,fun p ↦ ⟨0,1,⟨pointFrame p⟩⟩⟩

theorem simple_eq : power 0 = line.vanishing {0} := by
  refine (power 0).ext_on_support ((support 0).trans
    (vanishing_support submanifold.analytic).symm) ?_
  intro p hp
  rw [support] at hp
  rw [show p = (0:ℂ) from hp,simple_ideal,vanishing_atPoint,pointIdeal_stalk]

def simpleIso : submanifold.atlas.object ≅ (power 0).object :=
  submanifold.closedIso ≪≫ eqToIso (congrArg DefiningIdeal.object simple_eq.symm)

theorem dimension_zero (p : (power 0).base) : ModeledAt (power 0).object p 0 := by
  let q : ({0} : Set ℂ) := ⟨0,rfl⟩
  have h : submanifold.atlas.dim q = 0 :=
    (submanifold.dimension_eq (pointFrame q) (pointFrame q).here).1
  have hm : ModeledAt submanifold.atlas.object q 0 := h ▸ submanifold.atlas.modeledAt q
  exact hm.ofIsoAt simpleIso ((unique 0 _).trans (unique 0 p).symm)

theorem simple_manifold : IsComplexManifold (power 0).object :=
  (manifold_iff_nonSingular (complexSpace 0)).mpr (fun p ↦ ⟨0,dimension_zero p⟩)

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
