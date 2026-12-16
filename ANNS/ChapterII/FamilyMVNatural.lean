module

public import ANNS.ChapterII.FamilyMVLinear

/-! # ANNS II.3.73–74. The explicit boundary is natural in the complex and independent of a presentation as a resolution. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open CompactMV
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

variable [LocallyCompactSpace X]

variable {D} {G : Diagram E X} {F' : SheafOfModules.{0} (Coeff X)} {b : F' ⟶ G.K.X 0}
    (l : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) G.K b)
namespace Morphism
variable (φ : D.Morphism G)

def relativeCycles (U : Opens X) (q : ℕ) : D.relCycles U q →ₗ[ℂ] G.relCycles U q :=
  NonnegativeCohomology.cyclesMap _ _ (φ.onSupport (withinOpen U))
    (φ.comm_support (withinOpen U)) q

abbrev relativeMap (U : Opens X) (q : ℕ) := φ.inducedSupport (withinOpen U) q

omit [LocallyCompactSpace X] in
theorem relativeMap_class (U : Opens X) (q : ℕ) (c : D.relCycles U q) :
    φ.relativeMap U q (D.relClass U q c) = G.relClass U q (φ.relativeCycles U q c) := rfl

omit [LocallyCompactSpace X] in
theorem relativeMap_extend (i : U ≤ V) (q : ℕ) (x : D.On U q) :
    G.extend i q (φ.relativeMap U q x) = φ.relativeMap V q (D.extend i q x) :=
  φ.support_natural (openInclusion i) q x

omit [LocallyCompactSpace X] in
theorem relativeMap_extendTop (U : Opens X) (q : ℕ) (x : D.On U q) :
    G.extendTop U q (φ.relativeMap U q x) = φ.inducedCompact q (D.extendTop U q x) :=
  φ.support_natural (openCompact U) q x

/-- This uses only the map of complexes, not a comparison of the two augmentations. -/
theorem boundary_natural (h : U ⊔ V = ⊤) (q : ℕ) (x : D.On ⊤ q) :
    G.boundary l h q (φ.relativeMap ⊤ q x) =
      φ.relativeMap (U ⊓ V) (q+1) (D.boundary k h q x) := by
  obtain ⟨c,rfl⟩ := D.relClass_surjective ⊤ q x
  obtain ⟨u,v,e⟩ := D.split_cycle h q c
  obtain ⟨z,hu,hv⟩ := D.common_derivative q c u v e
  rw [D.boundary_lift k h q c u v e z hu hv,relativeMap_class,relativeMap_class]
  apply G.boundary_lift l h q _ (φ.onSupport (withinOpen U) q u) (φ.onSupport (withinOpen V) q v)
  · exact (map_sub (φ.onSections q) u.val v.val).symm.trans (congrArg (φ.onSections q) e)
  · exact (congrArg (φ.onSections (q+1)) hu).trans (φ.comm_top q u.val)
  · exact (congrArg (φ.onSections (q+1)) hv).trans (φ.comm_top q v.val)

end Morphism

end ANNS.ChapterII.LocalDeRham.Diagram
