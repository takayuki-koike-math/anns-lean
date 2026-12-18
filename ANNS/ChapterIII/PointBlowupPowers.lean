module

public import ANNS.ChapterIII.LiftedRay
public import ANNS.ChapterIII.RadialLifts

/-! # ANNS III.2.70. The powers of the reduced exceptional ideal detect all powers of the maximal ideal. -/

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

open Atlas PointBlowup SmoothLocus

variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} (c : Center M p n)

open ANNS.ChapterIII.VanishingOrder Cartier.Pullback

theorem reflects_point [T1Space X] : Reflects c.morphism c.divisor p := by
  apply reflects_of_lifts (chartProbe c) ⟨chart_injective c,chart_surjective c⟩
  intro v
  obtain ⟨w,rfl⟩ := Tautological.surjective (basis n) v
  exact ⟨_,arc_zero c w,probeArc c w,arc_zero c w,down_arc c w⟩

theorem power_test [T1Space X] (I : DefiningIdeal M.object) (m : ℕ) :
    (∀ y ∈ c.divisor, (extendIdeal c.morphism I).atPoint y ≤
      (vanishing c.atlas.object c.divisor).atPoint y ^ m) ↔
    I.atPoint p ≤ IsLocalRing.maximalIdeal (LocalRing M.object p) ^ m :=
  (reflects_point c).test (Set.Subset.refl _) I m

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
