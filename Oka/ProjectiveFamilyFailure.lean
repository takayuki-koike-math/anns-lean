module

public import Oka.ProjectiveFamilyJumpMap
public import Oka.AnalyticSpaceSplitChangeTests

/-! Flat proper examples with prescribed failure at a unique fibre. The geometric comparison is epic and fails to be monic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
open AnalyticSpace ComplexStalk
variable (b : Base) (D : Set Sphere) (hd : D.Finite)

theorem fibre_epi (p : Base) : Epi (fibreComparison b D hd p) :=
  (Split.compareDirect_epi (pointSquare p) (marked b D hd) stein
    (projection_stable (pointSquare p))).mpr (comparison_mono b D hd p)

theorem fibre_mono_iff (he : D.Nonempty) (p : Base) :
    Mono (fibreComparison b D hd p) ↔ p ≠ b ∨ D.ncard ≤ 1 :=
  (Split.compareDirect_mono (pointSquare p) (marked b D hd) stein
    (projection_stable (pointSquare p))).trans (ideal_epi b D hd he p)

theorem fibre_immersion (he : D.Nonempty) (p : Base) :
    ClosedImmersion (fibreComparison b D hd p) ↔ p ≠ b ∨ D.ncard ≤ 1 :=
  (Split.compareDirect_closed (pointSquare p) (marked b D hd) stein
    (projection_stable (pointSquare p))).trans (ideal_epi b D hd he p)

theorem fibre_not_mono (hn : 1 < D.ncard) : ¬ Mono (fibreComparison b D hd b) := by
  have he : D.Nonempty := (Set.ncard_pos hd).mp (by omega)
  exact fun e => ((fibre_mono_iff b D hd he b).mp e).elim (fun a => a rfl) (not_le.mpr hn)

include hd in
theorem not_flat_point (hn : 1 < D.ncard) : ¬ BaseChange.FlatAt (atPoint b) star := by
  intro a
  exact fibre_failure b D hd hn (iso_away b D hd (pointSquare b)
    ((Set.ncard_pos hd).mp (by omega)) fun z _ _ => Subsingleton.elim AnalyticSpace.star z ▸ a)
end Oka.Grauert.ProjectiveFamily
