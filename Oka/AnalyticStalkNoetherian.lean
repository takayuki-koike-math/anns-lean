module

public import Oka.AnalyticStalkOpen
public import Oka.AnalyticStalkNil

/-! Noetherianity for the ring stalk at every point, also at singular points and on nonreduced spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)


theorem reduced_noetherian (b : Atlas B) (p : Y) : IsNoetherianRing (stalk B.R p) := by
  obtain ⟨U,_,hu,h⟩ := b p ⊤ trivial
  let x : U := ⟨p,hu⟩
  have : IsNoetherianRing (stalk (Open.ring U B.R) x) := chart_noetherian h x
  exact isNoetherianRing_of_ringEquiv _ (fromOpen B.R U x)

include D in
theorem noetherian (b : Atlas B) (p : Y) : IsNoetherianRing (stalk S p) := by
  let _ := ring D p
  let _ := ring B.trivialThickening p
  have := reduced_noetherian b p
  exact of_nil_kernel (reduce D p) (reduce_onto D p) (kernel_fg D p) (kernel_nil D p)

theorem maximal_fg (b : Atlas B) (p : Y) : (maximal D p).FG :=
  (isNoetherianRing_iff_ideal_fg _).mp (noetherian D b p) _
end Oka.Grauert.StalkRing
