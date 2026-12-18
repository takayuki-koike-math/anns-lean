module

public import Oka.SplitExtensionLinear
public import Oka.CoherentExtensions

/-! Coherence of the split extension with no local freeness hypothesis on its nilpotent summand. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U V P Q : Opens X} {x : X} {I : Type}

theorem algebra_coherent (r : Coherent R (SheafOfModules.unit R)) (m : Coherent R M) :
    Coherent R (algebra T M) :=
  coherent_extension (splitting T M).shortExact r m

theorem coherent (r : Coherent R (SheafOfModules.unit R)) (m : Coherent R M) :
    Coherent (sheaf T M) (SheafOfModules.unit (sheaf T M)) :=
  FiniteExtension.reflect (inclusion T M) (algebra_coherent T M r m).1
    (algebra_coherent T M r m)
end Oka.Grauert.SplitExtension
