module

public import Oka.SplitExtensionThickening
public import Oka.AnalyticChartOperations

/-! The projection to the original space and its zero section preserve constants. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections StalkRing Normalize AnalyticChart RegularSequence AnalyticGerm
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U W P Q : Opens X} {x : X} {I : Type}

variable (m : M.IsFiniteType)

def projection : Layers.Lift (thickening T M m) T (Grauert.Map.id A) where
  σ := inclusion T M
  square _ _ := rfl

def zeroSection : Layers.Lift T (thickening T M m) (Grauert.Map.id A) where
  σ := quotient T M
  square _ _ := rfl

theorem projection_preserves (d : ℂ →+* Coeff R ⊤) :
    Preserves (projection T M m) (scalars T M d) d :=
  preserves_iff _ |>.mpr fun _ => rfl

theorem zero_preserves (d : ℂ →+* Coeff R ⊤) :
    Preserves (zeroSection T M m) d (scalars T M d) :=
  preserves_iff _ |>.mpr fun _ => rfl

abbrev into (x : X) : stalk R x →+* stalk (sheaf T M) x :=
  pullAt (projection T M m) x

theorem into_germ (h : x ∈ U) (a : Coeff R U) :
    into T M m x (germ R h a) = germ (sheaf T M) h (incl T M U a) :=
  pullAt_germ (projection T M m) x (U := U) h a
end Oka.Grauert.SplitExtension
