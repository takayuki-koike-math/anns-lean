module

public import ANNS.ChapterIII.StrictComposition

/-! # ANNS III.2.70. The support of the strict divisor is the strict transform of the support. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable (h : IsComplexManifold R) (g : IsComplexManifold T)
    (f : Over φ A) (s : Small R A)

include s in
theorem strict_support (L : Weil.Divisor R) :
    Weil.support (strictDivisor h g f L) = strict φ A (Weil.support L) := by
  apply Set.Subset.antisymm
  · rintro z ⟨Q,hq,hz⟩
    obtain ⟨P,rfl⟩ : Q ∈ Set.range (liftPrime h g f s) :=
      by_contra fun e ↦ hq (strict_else h g f s L e)
    rw [strict_at] at hq
    have ht : P.val ⊆ Weil.support L := fun _ hp ↦ ⟨P,hq,hp⟩
    exact closure_mono (Set.preimage_mono (f := φ.val.base)
      (sdiff_subset_sdiff_left (t := A) ht)) hz
  apply closure_minimal
  · rintro z ⟨⟨P,hP,hz⟩,ha⟩
    exact ⟨liftPrime h g f s P,by rwa [strict_at],subset_closure ⟨hz,ha⟩⟩
  exact Weil.support_closed _

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
