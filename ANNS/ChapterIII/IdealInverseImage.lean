module

public import ANNS.ChapterIII.EmbeddingCounit

/-! # ANNS III.2.164. The additive comparison in the local presentation of the second coherence theorem -/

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

namespace IdealComparison

variable (J : DefiningIdeal R) (Z : Set J.base)

abbrev upstairs := toTopSheaf (X := R.space.toTopCat) (structureSheaf R)

abbrev onClosed :=
  (toTopSheaf (X := J.base) (structureSheaf J.object)).obj (below J Z).asModule

abbrev onAmbient := (upstairs (R := R)).obj (cokernel (embedding J Z))

/-- The quotient as an ambient module pulls back to the full vanishing ideal.
The module-valued comparison before pulling back is `quotientIso`. -/
def inverseImage :
    (TopCat.Sheaf.pullback AddCommGrpCat J.j).obj (onAmbient J Z) ≅ onClosed J Z := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} J.j
  have : IsIso (a.counit.app (onClosed J Z)) :=
    AdditiveEmbedding.counit_iso J.j _ Topology.IsInducing.subtypeVal
  exact (TopCat.Sheaf.pullback AddCommGrpCat J.j).mapIso
    ((upstairs (R := R)).mapIso (quotientIso J Z)) ≪≫ asIso (a.counit.app (onClosed J Z))

theorem remark_2_164 (hR : IsComplexSpace R) (hJ : LocallyFinitelyGenerated J.asModule)
    (hZ : AnalyticSubset R (J.j '' Z)) :
    (sequence J Z).ShortExact ∧
      Nonempty ((TopCat.Sheaf.pullback AddCommGrpCat J.j).obj (onAmbient J Z) ≅ onClosed J Z) ∧
      Coherent (imageModule J Z) :=
  ⟨shortExact J Z,⟨inverseImage J Z⟩,
    coherent_right (shortExact J Z) hJ (theorem_2_163 hR hZ)⟩

end IdealComparison

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
