module

public import ANNS.ChapterIII.CrossingCubicChart

/-! # ANNS III.2.69. The projective nodal cubic from III.2.47 is normal crossing but not simple normal crossing. -/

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

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

open Atlas ANNS.Projective ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace Cubic
open NodalCubic

theorem off_node_normal (q : P 2) (hq : q ∈ curve) (hn : q ≠ node) :
    NormalAt (standard 2).object curve q := by
  let z : target := ⟨q,(target_iff hq).mpr hn⟩
  obtain ⟨p,hp⟩ := embed_range.ge (show z ∈ Subtype.val ⁻¹' curve from hq)
  have ht := open_pure ((standard 2).pure_iff.mp (standard_manifold 2).2.1) target
  have hs := open_pure ((standard 1).pure_iff.mp (standard_manifold 1).2.1) source
  have he := (SmoothLocus.section_embedding embed_regular back_regular embed_left).toEmbedding
  have hd : ((standard 2).openAtlas target).dim (embed p) =
      ((standard 1).openAtlas source).dim p + 1 := by rw [ht _,hs _]
  have hm := of_embedding he p hd
  rw [hp,embed_range] at hm
  exact NormalAt.open_image (SmoothLocus.atlasInclusion _ target) (E := curve) hm

theorem hypersurface : Codimension.Hypersurface (standard 2).object curve := by
  refine ⟨manifold 2,analytic_curve,fun p hp ↦ ?_⟩
  let q : J.base := ⟨p,NodalCubic.support.ge hp⟩
  have he := (closed_germ (R := (standard 2).object) curve q).symm.trans (NodalCubic.pure.2 q)
  exact Codimension.atPoint_eq (Dimension.smooth ((standard_manifold 2).2.1 p)) he

theorem normal : Normal (standard 2).object curve := by
  refine ⟨hypersurface,fun p hp ↦ ?_⟩
  by_cases h : p = node
  · rw [h]; exact at_node
  exact off_node_normal p hp h

theorem not_simple : ¬ Simple (standard 2).object curve := by
  have hc : curve ∈ Components.components (standard 2).object curve :=
    ⟨⟨analytic_curve,NodalCubic.irreducible,subset_rfl⟩,fun _ h _ ↦ h.2.2⟩
  intro hs
  obtain ⟨m,hm⟩ := hs.2 curve hc node node_mem
  exact singular ⟨m,(SmoothLocus.at_iff (R := (standard 2).object) (A := curve) origin).mp hm⟩

theorem distinction : Normal (standard 2).object curve ∧ ¬ Simple (standard 2).object curve :=
  ⟨normal,not_simple⟩

end Cubic

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
