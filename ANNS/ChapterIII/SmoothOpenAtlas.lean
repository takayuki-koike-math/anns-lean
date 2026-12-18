module

public import ANNS.ChapterIII.RetractionImage
public import ANNS.ChapterIII.OpenSmoothLocus
public import ANNS.ChapterIII.OpenRegularity

/-! # ANNS III.2.47. An atlas restriction as a ringed open subspace -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace SmoothLocus

open Atlas
variable {X : Type} [TopologicalSpace X] (L : Atlas X) (O : Opens X)

def atlasInclusion : (L.openAtlas O).object ⟶ L.object :=
  Atlas.morphism (L.open_embedding O).immersion.regular

instance atlasInclusion_open : LocallyRingedSpace.IsOpenImmersion (atlasInclusion L O).val := by
  apply Atlas.immersion (L.open_embedding O).immersion.regular O.isOpen.isOpenEmbedding_subtypeVal
  intro x g hg
  exact (good_open (w := g) (fun _ ↦ rfl)).mp hg

theorem atlas_iff (S : Set X) (p : O) :
    At L.object S p.val n ↔ At (L.openAtlas O).object (Subtype.val ⁻¹' S) p n :=
  open_iff (x := (show (L.openAtlas O).object.space from p)) (atlasInclusion L O) S

end SmoothLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
