module

public import ANNS.ChapterIII.VanishingSubspace

/-! # ANNS III.2.27. The stalk ideal of a finite union is the intersection of the stalk ideals -/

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

theorem idealStalk_union (A : Atlas X) (S T : Set X) (x : X) :
    A.idealStalk (S ∪ T) x = A.idealStalk S x ⊓ A.idealStalk T x := by
  refine Ideal.ext fun z ↦ ?_
  obtain ⟨U,hx,s,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  change _ ↔ _ ∈ A.idealStalk S x ∧ _ ∈ A.idealStalk T x
  rw [germ_vanish_iff (A := A) (U := U) s hx,germ_vanish_iff (A := A) (U := U) s hx,
    germ_vanish_iff (A := A) (U := U) s hx]
  constructor
  · rintro ⟨V,h,i,hV⟩
    exact ⟨⟨V,h,i,fun y hy ↦ hV y (Or.inl hy)⟩,⟨V,h,i,fun y hy ↦ hV y (Or.inr hy)⟩⟩
  rintro ⟨⟨V,h,i,hV⟩,⟨W,k,j,hW⟩⟩
  refine ⟨V ⊓ W,⟨h,k⟩,inf_le_left.trans i,?_⟩
  rintro y (hy|hy)
  · exact hV ⟨y.val,y.property.1⟩ hy
  exact hW ⟨y.val,y.property.2⟩ hy

end Atlas

end ANNS.ChapterIII.ComplexGeometry
