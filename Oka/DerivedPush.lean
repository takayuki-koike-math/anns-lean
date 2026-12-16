module

public import Oka.ExactPush
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! Derived direct images for finite maps. Acyclicity holds for all sheaves of modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D A B : Opens X} {M N : SheafOfModules.{0} R}

variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

variable [T2Space X]

theorem push_shortExact (h : FiniteOver f) (C : ShortComplex (SheafOfModules.{0} R))
    (hc : C.ShortExact) : (C.map (direct σ)).ShortExact :=
  let he : ∀ A : ShortComplex (SheafOfModules.{0} R), A.ShortExact → (A.map (direct σ)).ShortExact :=
    ((Functor.exact_tfae (direct σ)).out 2 1).mp (push_exact σ h)
  he C hc

def derived_zero (h : FiniteOver f) : (direct σ).rightDerived 0 ≅ direct σ :=
  let _ := preserves_homology σ h
  let _ := Functor.preservesFiniteLimits_of_preservesHomology (direct σ)
  (direct σ).rightDerivedZeroIsoSelf

theorem higher_zero (h : FiniteOver f) (n : ℕ) (M : SheafOfModules.{0} R) :
    IsZero (((direct σ).rightDerived (n + 1)).obj M) := by
  let J := injectiveResolution M
  let K := ((direct σ).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  apply IsZero.of_iso _ (J.isoRightDerivedObj (direct σ) (n+1))
  apply (K.exactAt_iff_isZero_homology _).mp
  rw [K.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)]
  exact push_exact σ h _ (J.exact_succ n)

end Oka.Transfer
