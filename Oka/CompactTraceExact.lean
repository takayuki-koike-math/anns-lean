module

public import Oka.CompactTraceExtension
public import Oka.ModuleFlasque

/-! Exactness and acyclic images of injectives. The finite-limits argument follows ANNS CompactTheta.exact_inverse. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompactTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X : Type} [TopologicalSpace X]
variable {Z : Set X} {F G : AbSheaf X} {U V : Opens X} {W : Opens Z} {K L : Set Z}

open ClosedSupport

theorem left {Y : Type} [TopologicalSpace Y] (f : TopCat.of Y ⟶ TopCat.of X) :
    PreservesFiniteLimits (inverseImage f) := by
  have flat {P Q : TopCat.{0}} (g : P ⟶ Q) : RepresentablyFlat (Opens.map g) := inferInstance
  let _ : RepresentablyFlat (Opens.map f) := flat f
  unfold inverseImage TopCat.Sheaf.pullback
  apply +allowSynthFailures CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits

theorem right {Y : Type} [TopologicalSpace Y] (f : TopCat.of Y ⟶ TopCat.of X) :
    PreservesFiniteColimits (inverseImage f) := by
  let _ := (adjunction f).isLeftAdjoint
  infer_instance

attribute [local instance] left right

theorem exact {C : ShortComplex (AbSheaf X)} (h : C.ShortExact) (Z : Set X) :
    (C.map (inverseImage (incl Z))).ShortExact :=
  h.map_of_exact _

variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}

theorem module_exact {C : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact) (Z : Set X) :
    ((C.map (SheafOfModules.toSheaf R)).map (inverseImage (incl Z))).ShortExact :=
  exact (under_exact h) Z

theorem injective [T2Space X] (h : IsCompact Z) (M : SheafOfModules.{0} R) [Injective M]
    (n : ℕ) : Subsingleton ((inv Z (under M)).H (n+1)) :=
  acyclic h (Grauert.flasque M) n
end Oka.Grauert.CompactTrace
