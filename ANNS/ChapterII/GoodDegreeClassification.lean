module

public import ANNS.ChapterII.GoodDegreeMonodromy
public import ANNS.ChapterII.GoodDegreeHurewicz
public import ANNS.ChapterII.GoodDegreeIndependence

/-! # II.3.85. Agreement of the I.7.32 and II.3.85 classifications -/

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
variable {ι : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    (c : Cocycle ι X G) (h : c.IsFlat)


open ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
variable {κ : Type} {U : κ → Opens X} (hu : iSup U = ⊤) (hg : Good U)

theorem singularTransition_independent {τ : Type} {V : τ → Opens X}
    (hv : iSup V = ⊤) (hV : Good V) :
    singularTransition c h hu hg = singularTransition c h hv hV := by
  unfold singularTransition
  rw [proposition_3_81_one_independent hu hg hv hV]

/-- No connectedness is required when checking the endpoint character
at all basepoints. The comparison can thus be used on disconnected spaces. -/
theorem singularTransition_iff {F : Type} [MulAction G F] [FaithfulSMul G F]
    (z : SingularCohomology X (Additive G) 1) :
    z = singularTransition c h hu hg ↔
      ∀ (x : X) (i : ι) (hi : x ∈ c.U i) (p : Path x x), (loopValue p (Additive G) z).toMul =
        (c.flatMonodromy (F := F) h i hi (Flat.classOf p))⁻¹ := by
  constructor
  · rintro rfl x i hi p
    exact remark_3_85_monodromy c h hu hg (F := F) i hi p
  · intro e
    apply loopValue_ext
    intro x p
    obtain ⟨i,hi⟩ := c.cover x
    exact Additive.toMul.injective ((e x i hi p).trans
      (remark_3_85_monodromy c h hu hg (F := F) i hi p).symm)

/-- The precise character isomorphism of I.7.32, applied to the ordinary
singular class of the given transition functions through II.3.81. -/
theorem remark_3_85_character [PathConnectedSpace X]
    {F : Type} [MulAction G F] [FaithfulSMul G F] {x : X} (i : ι) (hi : x ∈ c.U i)
    (g : Pi1 X x) :
    (characterCohomology x G).symm (singularTransition c h hu hg) g =
      (c.flatMonodromy (F := F) h i hi (MulOpposite.op g))⁻¹ := by
  obtain ⟨p,rfl⟩ := Hurewicz.loop_surjective x g
  rw [character_loop]
  exact remark_3_85_monodromy c h hu hg (F := F) i hi p

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

def singularEquiv (G F : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :
    Classes X G F ≃ SingularCohomology X (Additive G) 1 :=
  (sheafEquiv X G F).trans (proposition_3_81_one hu hg (Additive G)).toEquiv

theorem singularEquiv_apply [IsTopologicalGroup G]
    {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F]
    (P : Presented X G F) :
    singularEquiv hu hg G F (Quotient.mk (iso X G F) P) =
      singularTransition P.space.atlas.cocycle P.flat hu hg :=
  congrArg (proposition_3_81_one hu hg (Additive G)) (sheafEquiv_apply P)

end FlatClass
end ANNS.ChapterII.Transition
