module

public import ANNS.ChapterIII.StrictProductChange

/-! # ANNS III.2.71–72. The universal property of the inverse image ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

open ANNS.ChapterIII.Coherence
variable {J : DefiningIdeal T}

theorem pull_vanishes (f : S ⟶ R) (g : R ⟶ T) (J : DefiningIdeal T) :
    (extendIdeal g J).Vanishes f ↔ J.Vanishes (f ≫ g) := by
  rw [DefiningIdeal.vanishes_stalk,DefiningIdeal.vanishes_stalk]
  apply forall_congr'
  intro p
  rw [extended_stalk,Ideal.map_le_iff_le_comap]
  change _ ↔ J.atPoint ((f ≫ g).val.base p) ≤ RingHom.ker (Pullback.sharp (f ≫ g) p)
  rw [Pullback.sharp_comp]
  rfl

def Data.subset (Q : Data R J.object) : Q.obj ⟶ P.obj :=
  P.pair Q.complex Q.left (Q.right ≫ J.inclusionMap)

@[simp] theorem Data.subset_left (Q : Data R J.object) :
    P.subset Q ≫ P.left = Q.left := P.pair_left _ _ _

@[simp] theorem Data.subset_right (Q : Data R J.object) :
    P.subset Q ≫ P.right = Q.right ≫ J.inclusionMap := P.pair_right _ _ _

theorem Data.subset_vanishes (Q : Data R J.object) :
    (extendIdeal P.right J).Vanishes (P.subset Q) := by
  rw [pull_vanishes,P.subset_right]
  exact (J.universal _).mpr ⟨Q.right,rfl,fun y hy =>
    (cancel_mono J.inclusionMap).mp hy⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
