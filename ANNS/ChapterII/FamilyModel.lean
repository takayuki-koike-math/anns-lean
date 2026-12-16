module

public import ANNS.ChapterII.FamilySections
public import ANNS.ChapterII.LocalDRChange
public import ANNS.ChapterII.LocalDRInduced

/-! # ANNS II.3.70–74. Compare the derived functor with the subcomplex cut out by support. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

variable (S : Supports X)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

namespace Diagram
variable (D : Diagram E X)

abbrev Term (i : ℕ) := (D.w i).withSupport S
def δs (i : ℕ) := (D.w i).withSupportMap S (D.w (i+1)) (D.d i)

theorem sqs (i : ℕ) (s : D.Term S i) : D.δs S (i+1) (D.δs S i s) = 0 :=
  Subtype.ext (D.square i ⊤ s.val)

def supportModel : D.Model (gamma (Coeff X) S) (D.δs S) where
  e i := (D.w i).withSupportEquiv S
  comm _ _ := rfl

abbrev HsModel (q : ℕ) := NonnegativeCohomology.Cohomology (D.δs S) (D.sqs S) q

variable (hs : S.Enlarges) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

include h hs in
def supportComparison (q : ℕ) : (Hs S q).obj F ≃ₗ[ℂ] D.HsModel S q :=
  (D.supportModel S).compare (D.sqs S) (smooth_supported S hs (D := D) h) q

def toOrdinary (q : ℕ) : D.HsModel S q →ₗ[ℂ] D.Cohomology q :=
  NonnegativeCohomology.cohomologyMap (D.δs S) (D.sqs S) D.δ D.sq
    (fun i ↦ (D.Term S i).subtype) (fun _ _ ↦ rfl) q

include h hs in
theorem toOrdinary_apply (q : ℕ) (x : (Hs S q).obj F) :
    D.ordinary h q ((toComplex X).map ((discardH (Coeff X) S q).app F) x) =
      D.toOrdinary S q (D.supportComparison S hs h q x) :=
  Model.change_natural (smooth_supported S hs (D := D) h) (smooth_term_acyclic _ _ _ h)
    (discardSupport (Coeff X) S) (D.sqs S) D.sq
    (fun i ↦ (D.Term S i).subtype) (fun _ _ ↦ rfl) (D.supportModel S) D.globalModel
    (fun _ _ ↦ rfl) q x

end Diagram

end ANNS.ChapterII.LocalDeRham
