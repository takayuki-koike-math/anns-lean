module

public import ANNS.ChapterIII.OpenVanishingIdeal

/-! # ANNS III.2.134. Descent of generators of an ideal from an open immersion -/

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

open LocRingSpC


theorem finite_of_open (f : R ⟶ T) [hf : LocallyRingedSpace.IsOpenImmersion f.val]
    (J : DefiningIdeal R) (K : DefiningIdeal T)
    (he : ∀ y : R.space, ∀ z : LocalRing T (f.val.base y),
      localMap f y z ∈ J.atPoint y ↔ z ∈ K.atPoint (f.val.base y))
    (p : R.space) (h : J.FiniteAt p) : K.FiniteAt (f.val.base p) := by
  obtain ⟨U,hp,n,s,hs⟩ := h
  refine ⟨imageOpen f U,⟨p,hp,rfl⟩,n,fun i ↦ LocRingSpC.extend f U (s i),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hm : Ideal.comap (localMap f y) (J.atPoint y) = K.atPoint (f.val.base y) :=
    Ideal.ext (he y)
  refine hm.symm.trans ?_
  rw [hs y hy,← map_generated f s hy]
  exact Ideal.comap_map_of_bijective (localMap f y) (openStalk f y).bijective

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
