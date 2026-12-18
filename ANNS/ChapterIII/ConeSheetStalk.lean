module

public import ANNS.ChapterIII.ConeSmooth
public import ANNS.ChapterIII.StalkSurjections

/-! # ANNS III.2.68. The cover induces isomorphisms of local rings everywhere off the origin -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

namespace Sheet

open Ramification.Square

open SmoothLocus Cartier.Puncture Cartier.Pullback

variable (u : Data)

theorem section_comp :
    Atlas.morphism (front_regular u) ≫ Atlas.morphism (inverse_regular u) =
      𝟙 (Node.A.openAtlas (src u)).object :=
  Functions.morphism_ext (TopCat.ext (left_inverse u))

theorem square_map :
    atlasInclusion Node.A (src u) ≫ Atlas.morphism regular =
      Atlas.morphism (front_regular u) ≫ atlasInclusion A (tgt u) :=
  Functions.morphism_ext rfl

theorem ambient_surj (w : src u) : Function.Surjective (sharp (Atlas.morphism regular) w.val) := by
  apply left_surj (f := atlasInclusion Node.A (src u)) w
    (openStalk _ _).injective
  rw [square_map]
  exact comp_surj _ (section_surj (section_comp u) w) (openStalk _ _).surjective

theorem stalk_surj (w : H 2) (hw : w ≠ 0) : Function.Surjective (sharp coverMap w) := by
  obtain ⟨u,hu⟩ := exists_at hw
  apply right_surj (g := J.inclusionMap)
  rw [composite]
  exact ambient_surj u ⟨w,hu⟩

def stalkEquiv (w : H 2) (hw : w ≠ 0) :
    LocalRing X (π w) ≃+* LocalRing P w :=
  RingEquiv.ofBijective (sharp coverMap w) ⟨stalk_inj w,stalk_surj w hw⟩

end Sheet

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
