module

public import ANNS.ChapterIII.PointDilation

/-! # ANNS III.2.35. On a one-point space a morphism is determined by the global ring map -/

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

theorem ext_global (u v : point ⟶ point) (h : ∀ s, pull u s = pull v s) : u = v := by
  have e := same_base u v
  apply Subtype.ext
  let a := u.val
  let b := v.val
  change a = b
  change a.base = b.base at e
  change ∀ s, a.c.app (op ⊤) s = b.c.app (op ⊤) s at h
  clear_value a b
  apply LocallyRingedSpace.Hom.ext'
  rcases a with ⟨⟨a,α⟩,ha⟩
  rcases b with ⟨⟨b,β⟩,hb⟩
  change a = b at e
  subst b
  have he : α = β := by
    apply NatTrans.ext
    funext D
    apply ConcreteCategory.hom_ext
    intro s
    apply TopCat.Presheaf.section_ext point.space.sheaf ((Opens.map a).obj D.unop)
    intro p hp
    have eq : D = op (⊤ : Opens point.space) := by
      apply unop_injective
      apply top_unique
      intro q _
      rw [show q = a p from (unique 1 q).trans (unique 1 (a p)).symm]
      exact hp
    subst D
    exact congrArg (point.space.presheaf.germ _ p hp) (h s)
  subst β
  rfl

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
