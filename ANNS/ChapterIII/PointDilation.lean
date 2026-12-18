module

public import ANNS.ChapterIII.DoublePointExample
public import ANNS.ChapterIII.SubspaceMap
public import ANNS.ChapterIII.ScalarGerm

/-! # ANNS III.2.35. Dilation gives endomorphisms of every thickened origin -/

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

open LocalCoordinates

def dilation (a : ℂ) : line.object ⟶ line.object :=
  morphism (A := line) (B := line) (F := fun z ↦ a * z)
    fun _ ↦ line_iff.mpr (line_good.mpr (analyticAt_const.mul analyticAt_id))

theorem dilation_z (a : ℂ) : pull (dilation a) (variableZ ⊤) =
    line.object.scalar a * (show Sections line.object.space ⊤ from variableZ ⊤) := rfl

theorem preserves (k : ℕ) (a : ℂ) : (power k).Pulls (power k) (dilation a) := by
  rw [DefiningIdeal.pulls_iff,power,DefiningIdeal.vanishes_generated]
  intro p _
  let J := power k
  let u := J.inclusionMap ≫ dilation a
  have e : pull u (variableZ ⊤ ^ (k+1)) = 0 := by
    change J.restriction ⊤ (pull (dilation a) _) = 0
    rw [map_pow,dilation_z,mul_pow,map_mul]
    have hv : J.restriction ⊤ (variableZ ⊤ ^ (k+1)) = 0 :=
      (J.kernel_iff _).mpr (DefiningIdeal.generated_member (R := line.object)
        (fun _ : Fin 1 ↦ variableZ ⊤ ^ (k+1)) 0)
    rw [hv,mul_zero]
  exact (local_global u p _).trans ((congrArg (globalGerm J.object p) e).trans (map_zero _))

abbrev point := (power 1).object

def scale (a : ℂ) : point ⟶ point :=
  (power 1).induced _ (dilation a) (preserves 1 a)

theorem scale_eps (a : ℂ) : pull (scale a) infinitesimal = point.scalar a * infinitesimal := by
  refine ((power 1).induced_global _ _ (preserves 1 a) (variableZ ⊤)).trans ?_
  exact map_mul ((power 1).restriction ⊤) (line.object.scalar a) (variableZ ⊤)

theorem same_base (u v : point ⟶ point) : u.val.base = v.val.base := by
  apply ConcreteCategory.hom_ext
  intro p
  exact (unique 1 _).trans (unique 1 _).symm

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
