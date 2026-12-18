module

public import ANNS.ChapterIII.JointEquations
public import ANNS.ChapterIII.TwoQuotients

/-! # ANNS III.2.36. Adjoining arbitrary lifts identifies the iterated quotient over the original ambient space -/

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

namespace IteratedQuotient

open LocalCoordinates

variable {S : LocRingSpC}

variable (g : Fin n → Sections R.space ⊤) (f : Fin m → Sections R.space ⊤)
    (J : DefiningIdeal (equations (R := R) g).object)
    (t : Fin m → Sections (equations (R := R) g).object.space ⊤)
    (he : J = equations t)
    (ht : ∀ i, (equations (R := R) g).restriction ⊤ (f i) = t i)

include he ht in
theorem joint_matches : ClosedChart.Matches (joint g f) J (equations g).inclusionMap := by
  subst J
  intro T u
  rw [joint_iff,kills,and_iff_right
    (((equations g).kills_iff _).mp (ClosedEmbedding.kills_comp u))]
  exact forall_congr' fun i ↦ by rw [← ht i]; rfl

theorem first_vanishes : (equations (R := R) g).Vanishes (joint g f).inclusionMap :=
  ((joint_iff g f _).mp (vanishes_self _)).1

def byLifts : J.object ≅ (joint g f).object :=
  iso _ _ _ (joint_matches g f J t he ht) (first_vanishes g f)

theorem byLifts_comp :
    (byLifts g f J t he ht).hom ≫ (joint g f).inclusionMap =
      J.inclusionMap ≫ (equations g).inclusionMap :=
  iso_comp _ _ _ _ _

end IteratedQuotient

end ANNS.ChapterIII.ComplexGeometry
