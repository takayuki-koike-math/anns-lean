module

public import ANNS.ChapterII.LocalDRChange
public import ANNS.ChapterII.LocalDRInduced

/-! # ANNS II.3.65, II.3.73. Compatibility with the canonical derived morphism forgetting compact support. -/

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

attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

/-- The actual inclusion of modules of sections. -/
def forgetCompact (X : TopCat.{0}) [T2Space X] : Γc X ⟶ Γ X where
  app A := ModuleCat.ofHom (supported (Coeff X) (Supports.compact X) A).subtype
  naturality := fun _ _ _ ↦ rfl

/-- The morphism of derived functors induced by inclusion of sections. -/
def forgetSupport (X : TopCat.{0}) [T2Space X] (q : ℕ) : Hc X q ⟶ H X q :=
  CategoryTheory.Functor.whiskerRight (NatTrans.rightDerived (forgetCompact X) q) (toComplex X)

namespace Diagram
variable (D : Diagram E X)

def discard (n : ℕ) : D.Compact n →ₗ[ℂ] (D.P n).obj ⊤ := (D.w n).compact.subtype

theorem discard_d (n : ℕ) (s : D.Compact n) :
    D.discard (n+1) (D.δc n s) = D.δ n (D.discard n s) := rfl

def forget (q : ℕ) : D.CompactCohomology q →ₗ[ℂ] D.Cohomology q :=
  NonnegativeCohomology.cohomologyMap D.δc D.sqc D.δ D.sq D.discard D.discard_d q

theorem forget_classOf (q : ℕ) (z : NonnegativeCohomology.cycles D.δc q) :
    D.forget q (NonnegativeCohomology.classOf D.δc D.sqc q z) =
      NonnegativeCohomology.classOf D.δ D.sq q
        ⟨z.val.val,congrArg Subtype.val z.property⟩ := rfl

variable {A : SheafOfModules.{0} (Coeff X)} {a : A ⟶ D.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

theorem forget_comparison (q : ℕ) (x : (Hc X q).obj A) :
    D.ordinary h q ((forgetSupport X q).app A x) =
      D.forget q (D.compactlySupported h q x) :=
  Model.change_natural (smooth_term_compact_acyclic _ _ _ h) (smooth_term_acyclic _ _ _ h)
    (forgetCompact X) D.sqc D.sq D.discard D.discard_d D.compactModel D.globalModel
      (fun _ _ ↦ rfl) q x

variable {D} {B : Diagram E X}

theorem Morphism.forget_natural (φ : D.Morphism B) (q : ℕ) (x : D.CompactCohomology q) :
    B.forget q (φ.inducedCompact q x) = φ.induced q (D.forget q x) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end Diagram

end ANNS.ChapterII.LocalDeRham
