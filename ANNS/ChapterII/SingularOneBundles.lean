module

public import ANNS.ChapterII.SingularOneCharacter
public import ANNS.ChapterII.SingularOneSmall

/-! # ANNS II.3.85. Flat isomorphism on disconnected locally path connected spaces. The empty space is allowed. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Transition.FlatClass

open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

variable {G F : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F]

open ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

abbrev transition (P : Presented X G F) := cech P.space.atlas.cocycle P.flat
abbrev singular (P : Presented X G F) := transitionClass P.space.atlas.cocycle P.flat

theorem isomorphic_of_equal (P Q : Presented X G F) (e : transition P = transition Q) :
    P.Isomorphic Q := by
  obtain ⟨D,hD,hl⟩ := change_of_cech_eq P.flat Q.flat e
  exact P.space.atlas.flatIsomorphic_of_change Q.space.atlas P.flat Q.flat D hD hl

omit [IsTopologicalGroup G] in
theorem equal_transport (P Q : Presented X G F) (e : P.Isomorphic Q) (x : X) :
    P.monodromy x = Q.monodromy x :=
  (conjugate_iff_eq x G _ _).mp
    (P.space.atlas.conjugate_of_flatIsomorphic Q.space.atlas P.flat Q.flat _ _
      (P.space.atlas.cover x).choose_spec (Q.space.atlas.cover x).choose_spec e)

omit [IsTopologicalGroup G] [ContinuousSMul G F] in
theorem singular_of_transport (P Q : Presented X G F)
    (e : ∀ x, P.monodromy x = Q.monodromy x) : singular P = singular Q := by
  apply loopValue_ext
  intro x p
  apply Additive.toMul.injective
  refine (monodromy _ P.flat (F := F) _ (P.space.atlas.cover x).choose_spec p).trans ?_
  exact (congrArg (fun ρ : Rep x G ↦ (ρ (Flat.classOf p))⁻¹) (e x)).trans
    (monodromy _ Q.flat (F := F) _ (Q.space.atlas.cover x).choose_spec p).symm

variable [LocallyPathConnectedSpace X]

theorem isomorphic_iff_singular (P Q : Presented X G F) :
    P.Isomorphic Q ↔ singular P = singular Q :=
  ⟨fun e ↦ singular_of_transport P Q (equal_transport P Q e),
    fun e ↦ isomorphic_of_equal P Q (DegreeOne.global_injective (Additive G) e)⟩

theorem isomorphic_iff_all (P Q : Presented X G F) :
    P.Isomorphic Q ↔ ∀ x, P.monodromy x = Q.monodromy x :=
  ⟨equal_transport P Q,fun e ↦ (isomorphic_iff_singular P Q).mpr (singular_of_transport P Q e)⟩

theorem isomorphic_iff_transition (P Q : Presented X G F) :
    P.Isomorphic Q ↔ transition P = transition Q :=
  ⟨fun e ↦ DegreeOne.global_injective (Additive G) ((isomorphic_iff_singular P Q).mp e),
    isomorphic_of_equal P Q⟩

def equivalence : Setoid (Presented X G F) where
  r := fun P Q ↦ P.Isomorphic Q
  iseqv := by
    constructor
    · exact fun P ↦ (isomorphic_iff_transition P P).mpr rfl
    · exact fun {P Q} h ↦ (isomorphic_iff_transition Q P).mpr ((isomorphic_iff_transition P Q).mp h).symm
    · exact fun {P Q R} h k ↦ (isomorphic_iff_transition P R).mpr
        (((isomorphic_iff_transition P Q).mp h).trans ((isomorphic_iff_transition Q R).mp k))

def remark_3_85_global (X : TopCat.{0}) [LocallyPathConnectedSpace X] (G F : Type)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :
    Quotient (equivalence (X := X) (G := G) (F := F)) ≃ Global (sheaf X G) 1 := by
  refine Equiv.ofBijective (Quotient.lift transition (fun P Q h ↦
    (isomorphic_iff_transition P Q).mp h)) ⟨?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y (fun P Q e ↦ Quotient.sound
      ((isomorphic_iff_transition P Q).mpr e))
  · intro x
    obtain ⟨ι,c,hc,he⟩ := cech_surjective x
    exact ⟨Quotient.mk _ ⟨(Datum.mk ι c).bundle F,hc⟩,he⟩

end ANNS.ChapterII.Transition.FlatClass
