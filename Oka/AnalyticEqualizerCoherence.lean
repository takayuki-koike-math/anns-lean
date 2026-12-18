module

public import Oka.AnalyticEqualizerSpace
public import Oka.ClosedQuotientCoherent
public import Oka.AtlasCoherence

/-! Coherence on the equalizer and its closed embedding into the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEqualizer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {x : X} {y : Y} {I : Type}
variable {j k : TopCat.of X ⟶ TopCat.of Y} (g : Map A B j) (h : Map A B k)
variable [T2Space Y] (a : Atlas A) (b : Atlas B)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
include a b

theorem coherent : Coherent (sheaf g h) (SheafOfModules.unit (sheaf g h)) :=
  ClosedQuotient.coherent (unthick A) (equations g h) a.scalars a
    (local_equations g h a b) a.coherent

theorem coherent_iff (M : SheafOfModules.{0} (sheaf g h)) :
    Coherent (sheaf g h) M ↔ Coherent A.R (push (embed g h a b).σ M) :=
  ClosedQuotient.coherent_iff (unthick A) (equations g h) a.scalars a
    (local_equations g h a b) a.coherent
end Oka.Grauert.AnalyticEqualizer
