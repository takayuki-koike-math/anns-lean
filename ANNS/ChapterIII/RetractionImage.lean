module

public import ANNS.ChapterIII.OpenSmoothLocus
public import ANNS.ChapterIII.EmbeddedImage
public import ANNS.ChapterIII.VanishingSubspace

/-! # ANNS III.2.44. A holomorphic section with a holomorphic retraction defines a smooth reduced subspace -/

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

open DefiningIdeal
namespace SmoothLocus

open Atlas
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Y} {G : Y → X} {L : Atlas X} {M : Atlas Y}

theorem of_embedding (h : L.ProperEmbedding M F) (x : X) (hn : ModeledAt L.object x n) :
    At M.object (Set.range F) (F x) n := by
  unfold At
  rw [atlas_vanishing]
  refine ⟨h.image.closedIso.hom.val.base (h.biholo.e x),h.image.closedIso_base _,?_⟩
  exact (hn.ofIsoAt h.biholo.toIso (y := h.biholo.e x) rfl).ofIsoAt h.image.closedIso rfl

theorem section_embedding [T2Space Y] (hf : L.Regular M F) (hg : M.Regular L G)
    (h : Function.LeftInverse G F) : L.ProperEmbedding M F := by
  have hGF : G ∘ F = id := funext h
  have he : L.Embedding M F := by
    refine ⟨fun x ↦ (left_inverse_iff (hf x)).mpr ⟨G,hg _,Eventually.of_forall h⟩,
      Topology.IsEmbedding.of_comp hf.continuous hg.continuous ?_⟩
    rw [hGF]
    exact .id
  apply he.proper_iff.mpr
  rw [show Set.range F = {x | F (G x) = x} from Set.ext fun z ↦
    ⟨fun ⟨t,ht⟩ ↦ by subst z; exact congrArg F (h t),fun e ↦ ⟨G z,e⟩⟩]
  exact isClosed_eq (hf.continuous.comp hg.continuous) continuous_id

end SmoothLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
