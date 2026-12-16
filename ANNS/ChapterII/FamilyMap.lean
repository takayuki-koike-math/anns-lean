module

public import ANNS.ChapterII.FamilyModel

/-! # ANNS II.3.70–74. Functoriality of the supported complex in a morphism of resolutions. -/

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

variable {D G : Diagram E X}
namespace Morphism
variable (φ : D.Morphism G)

def onSupport (i : ℕ) : D.Term S i →ₗ[ℂ] G.Term S i :=
  (D.w i).withSupportMap S (G.w i) (φ.f i)

theorem comm_support (i : ℕ) (s : D.Term S i) :
    φ.onSupport S (i+1) (D.δs S i s) = G.δs S i (φ.onSupport S i s) :=
  Subtype.ext (φ.comm_top i s.val)

def inducedSupport (q : ℕ) : D.HsModel S q →ₗ[ℂ] G.HsModel S q :=
  NonnegativeCohomology.cohomologyMap (D.δs S) (D.sqs S) (G.δs S) (G.sqs S)
    (φ.onSupport S) (φ.comm_support S) q

variable (hs : S.Enlarges) {F : SheafOfModules.{0} (Coeff X)}
    {a : F ⟶ D.K.X 0} {b : F ⟶ G.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) G.K b)
    (hφ : a ≫ φ.map.f 0 = b)

include hφ in
theorem support_induced (q : ℕ) (x : (Hs S q).obj F) :
    G.supportComparison S hs k q x = φ.inducedSupport S q (D.supportComparison S hs h q x) :=
  Model.natural (smooth_supported S hs (D := D) h) (smooth_supported S hs (D := G) k)
    φ.map hφ (D.sqs S) (G.sqs S) (φ.onSupport S) (φ.comm_support S)
    (D.supportModel S) (G.supportModel S) (fun _ _ ↦ rfl) q x

include hφ hs h k in
theorem support_bijective (q : ℕ) : Function.Bijective (φ.inducedSupport S q) := by
  let e := D.supportComparison S hs h q
  have he : ⇑(φ.inducedSupport S q) = ⇑(e.symm.trans (G.supportComparison S hs k q)) := by
    funext z
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,φ.support_induced S hs h k hφ]
  rw [he]
  exact LinearEquiv.bijective _

end Morphism
end Diagram

end ANNS.ChapterII.LocalDeRham
