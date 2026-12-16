module

public import ANNS.ChapterII.FamilyMap

/-! # ANNS II.3.70–74. Enlarging supports on cocycles, cohomology and the derived functor. -/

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

variable {S T Z : Supports X} (h : S.sets ⊆ T.sets)

def enlarge (i : ℕ) : D.Term S i →ₗ[ℂ] D.Term T i :=
  Submodule.inclusion fun _ hx ↦ h hx

theorem enlarge_d (i : ℕ) (s : D.Term S i) :
    D.enlarge h (i+1) (D.δs S i s) = D.δs T i (D.enlarge h i s) := rfl

def enlargeMap (q : ℕ) : D.HsModel S q →ₗ[ℂ] D.HsModel T q :=
  NonnegativeCohomology.cohomologyMap (D.δs S) (D.sqs S) (D.δs T) (D.sqs T)
    (D.enlarge h) (D.enlarge_d h) q

theorem enlargeMap_classOf (q : ℕ) (z : NonnegativeCohomology.cycles (D.δs S) q) :
    D.enlargeMap h q (NonnegativeCohomology.classOf _ (D.sqs S) q z) =
      NonnegativeCohomology.classOf _ (D.sqs T) q
        ⟨D.enlarge h q z.val,by
          have hz : D.δs S q z.val = 0 := z.property
          change D.δs T q (D.enlarge h q z.val) = 0
          rw [← enlarge_d,hz,map_zero]⟩ := rfl

theorem enlargeMap_comp (k : T.sets ⊆ Z.sets) (q : ℕ) (x : D.HsModel S q) :
    D.enlargeMap k q (D.enlargeMap h q x) = D.enlargeMap (h.trans k) q x := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem enlargeMap_forget (q : ℕ) (x : D.HsModel S q) :
    D.toOrdinary T q (D.enlargeMap h q x) = D.toOrdinary S q x := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

variable {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

theorem enlargeMap_apply (hs : S.Enlarges) (ht : T.Enlarges) (q : ℕ) (x : (Hs S q).obj F) :
    D.supportComparison T ht k q ((toComplex X).map ((enlargeH (Coeff X) h q).app F) x) =
    D.enlargeMap h q (D.supportComparison S hs k q x) :=
  Model.change_natural (smooth_supported S hs (D := D) k)
    (smooth_supported T ht (D := D) k) (enlargeSupport (Coeff X) h)
    (D.sqs S) (D.sqs T) (D.enlarge h) (D.enlarge_d h)
    (D.supportModel S) (D.supportModel T) (fun _ _ ↦ rfl) q x

variable {D} {G : Diagram E X}

theorem Morphism.support_natural (φ : D.Morphism G) (q : ℕ) (x : D.HsModel S q) :
    G.enlargeMap h q (φ.inducedSupport S q x) =
      φ.inducedSupport T q (D.enlargeMap h q x) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end Diagram

end ANNS.ChapterII.LocalDeRham
