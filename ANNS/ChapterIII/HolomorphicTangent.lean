module

public import ANNS.ChapterIII.TangentTrivializations
public import ANNS.ChapterIII.BundleSections

/-! # ANNS III.2, (139). The holomorphic tangent bundle and its sections -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle BundleAtlas

namespace Tangent

variable {A : Atlas X} (h : A.Pure n)

def atlas (h : A.Pure n) : Atlas (total h) :=
  BundleAtlas.atlas A (plain n) (frame h) (cover h) (compatible h)

theorem manifold [T2Space X] [SecondCountableTopology X] :
    IsComplexManifold (atlas h).object :=
  BundleAtlas.manifold A (plain n) (frame h) (cover h) (compatible h)

theorem dimension : (atlas h).Pure (n+n) :=
  BundleAtlas.pure A (plain n) (frame h) (cover h) (compatible h) h (plain_pure _)

theorem projection : (atlas h).Regular A (proj h) :=
  BundleAtlas.projection A (plain n) (frame h) (cover h) (compatible h)

theorem forward (p : X) {v : total h} (hv : proj h v ∈ (h.coord p).source) :
    (atlas h).RegularAt (A.prod (plain n)) (frame h p) v :=
  BundleAtlas.trivialization A _ _ _ (compatible h) p ((frame h p).mem_source.mpr hv)

theorem backward (p : X) {z : X} (hz : z ∈ (h.coord p).source) (v : H n) :
    (A.prod (plain n)).RegularAt (atlas h) (frame h p).toOpenPartialHomeomorph.symm (z,v) :=
  BundleAtlas.trivialization_inv A _ _ _ (compatible h) p ((frame h p).mem_target.mpr hz)

theorem vector_iff {s : X → total h} (hs : ∀ p, proj h (s p) = p) {p z : X}
    (hz : z ∈ (h.coord p).source) :
    A.RegularAt (atlas h) s z ↔ A.Good (fun x ↦ (frame h p (s x)).2) z :=
  (BundleAtlas.section_iff A _ _ _ (compatible h) hs (i := p) hz).trans regular_plain

theorem vector_field_iff {s : X → total h} (hs : ∀ p, proj h (s p) = p) :
    A.Regular (atlas h) s ↔
      ∀ p z, z ∈ (h.coord p).source → ∀ j, A.Good (fun x ↦ (frame h p (s x)).2 j) z :=
  ⟨fun hr _ z hz ↦ good_pi.mp ((vector_iff h hs hz).mp (hr z)),fun ht z ↦
    (vector_iff h hs (h.mem z)).mpr (good_pi.mpr (ht z z (h.mem z)))⟩

end Tangent

end ANNS.ChapterIII.ComplexGeometry
