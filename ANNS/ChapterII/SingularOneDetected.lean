module

public import ANNS.ChapterII.SingularOneTest

/-! # ANNS II.3.85. Actual flat bundle classes for regular actions and complex lines on any space. -/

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

open Filter Topology


def detectedIso (h : Detects X G F) : Setoid (Presented X G F) where
  r := fun P Q ↦ P.Isomorphic Q
  iseqv := by
    have he := isomorphic_iff_detected h
    constructor
    · exact fun P ↦ (isomorphic_iff_detected h P P).mpr rfl
    · exact fun {P Q} h ↦ (he Q P).mpr ((he P Q).mp h).symm
    · exact fun {P Q R} h k ↦ (he P R).mpr
        (((he P Q).mp h).trans ((he Q R).mp k))

def classifyDetected (X : TopCat.{0}) (G F : Type)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] (h : Detects X G F) :
    Quotient (detectedIso h) ≃ Global (sheaf X G) 1 := by
  refine Equiv.ofBijective (Quotient.lift transition (fun P Q e ↦
    (isomorphic_iff_detected h P Q).mp e)) ⟨?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y (fun P Q e ↦ Quotient.sound
      ((isomorphic_iff_detected h P Q).mpr e))
  · intro x
    obtain ⟨ι,c,hc,he⟩ := cech_surjective x
    exact ⟨Quotient.mk _ ⟨(Datum.mk ι c).bundle F,hc⟩,he⟩


theorem classifyDetected_apply (h : Detects X G F) (P : Presented X G F) :
    classifyDetected X G F h (Quotient.mk (detectedIso h) P) = transition P := rfl

def regularClasses (X : TopCat.{0}) (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    Quotient (detectedIso (detects_regular (X := X) (G := G))) ≃ Global (sheaf X G) 1 :=
  classifyDetected X G G detects_regular

def flatLines (X : TopCat.{0}) :
    Quotient (detectedIso (detects_line (X := X))) ≃ Global (sheaf X ℂˣ) 1 :=
  classifyDetected X ℂˣ ℂ detects_line

theorem line_iso_iff (P Q : Presented X ℂˣ ℂ) :
    P.Isomorphic Q ↔ transition P = transition Q := isomorphic_iff_detected detects_line P Q

theorem iso_iff_connected [LocallyConnectedSpace X] (P Q : Presented X G F) :
    P.Isomorphic Q ↔ transition P = transition Q := isomorphic_iff_detected detects_connected P Q

end ANNS.ChapterII.Transition.FlatClass
