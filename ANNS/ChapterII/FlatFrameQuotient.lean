module

public import ANNS.ChapterII.TransitionCharacter

/-! # II.3.85. Changes of flat frames on arbitrary topological spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

namespace FlatClass
open scoped Classical

variable {G F : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F]

/-- The equivalence relation of II.3.85 uses locally constant changes of flat
frames on a common refinement. This definition works even on disconnected bases. -/
def changeEquiv (P Q : Presented X G F) : Prop :=
  ∃ (τ : Type) (D : Change P.space.atlas.cocycle Q.space.atlas.cocycle τ),
    D.Compatible ∧ Flat.LocallyConstant _ _ D

omit [IsTopologicalGroup G] [ContinuousSMul G F] in
theorem changeEquiv_iff (P Q : Presented X G F) :
    changeEquiv P Q ↔ cech P.space.atlas.cocycle P.flat = cech Q.space.atlas.cocycle Q.flat := by
  constructor
  · rintro ⟨_,D,hD,hl⟩
    exact cech_eq_of_change P.flat Q.flat D hD hl
  · intro h
    obtain ⟨D,hD,hl⟩ := change_of_cech_eq P.flat Q.flat h
    exact ⟨_,D,hD,hl⟩

theorem changeEquiv.isomorphic {P Q : Presented X G F} (h : changeEquiv P Q) :
    P.Isomorphic Q := by
  obtain ⟨_,D,hD,hl⟩ := h
  exact P.space.atlas.flatIsomorphic_of_change Q.space.atlas P.flat Q.flat D hD hl

theorem changeEquiv_iff_isomorphic [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (P Q : Presented X G F) : changeEquiv P Q ↔ P.Isomorphic Q :=
  (changeEquiv_iff P Q).trans (class_eq_iff P Q)

variable (X G F)

def frameSetoid : Setoid (Presented X G F) where
  r := changeEquiv
  iseqv := by
    constructor
    · exact fun P ↦ (changeEquiv_iff P P).mpr rfl
    · exact fun {P Q} h ↦ (changeEquiv_iff Q P).mpr ((changeEquiv_iff _ _).mp h).symm
    · exact fun {P Q R} h k ↦ (changeEquiv_iff P R).mpr
        (((changeEquiv_iff _ _).mp h).trans ((changeEquiv_iff _ _).mp k))

def byFrames : Quotient (frameSetoid X G F) ≃ Global (sheaf X G) 1 := by
  let f : Presented X G F → Global (sheaf X G) 1 := fun P ↦ cech P.space.atlas.cocycle P.flat
  let k : Quotient (frameSetoid X G F) → Global (sheaf X G) 1 :=
    Quotient.lift f (fun P Q h ↦ (changeEquiv_iff P Q).mp h)
  refine Equiv.ofBijective k ⟨?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun P Q h ↦ Quotient.sound ((changeEquiv_iff P Q).mpr h)
  · intro x
    obtain ⟨ι,c,hc,he⟩ := cech_surjective x
    exact ⟨Quotient.mk (frameSetoid X G F) ⟨(Datum.mk ι c).bundle F,hc⟩,he⟩

end FlatClass
end ANNS.ChapterII.Transition
