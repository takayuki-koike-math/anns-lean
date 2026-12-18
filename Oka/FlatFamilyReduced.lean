module

public import Oka.FlatFamilyEuler

/-! Proper holomorphic maps of reduced analytic spaces. The base may be singular. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ReducedFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (g : Map A B f) (M : SheafOfModules.{0} A.R) (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : IsProperMap f) (hM : Coherent A.R M)
variable (flat : ∀ x, FlatOver (liftReduced g) M a.scalars x)
include hf hM flat

abbrev H := FlatFamily.H (liftReduced g) M b.scalars b
abbrev h := FlatFamily.h (liftReduced g) M b.scalars b
abbrev chi := FlatFamily.chi (liftReduced g) M b.scalars b
abbrev beta := FlatFamily.beta (liftReduced g) M b.scalars a b

theorem upper (q : ℕ) : UpperSemicontinuous (h g M b q) :=
  FlatFamily.upper (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM rfl flat
    (Atlas.coherent b) q

theorem jump (q k : ℕ) : AnalyticSubset B {p | k ≤ h g M b q p} :=
  FlatFamily.jump (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM rfl flat
    (Atlas.coherent b) q k

theorem euler : IsLocallyConstant (chi g M b) :=
  FlatFamily.euler (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM rfl flat
    (Atlas.coherent b)

theorem partial_jump (q : ℕ) (j : ℤ) :
    AnalyticSubset B {p | j ≤ Perfect.partialEuler (h g M b) q p} :=
  FlatFamily.partial_jump (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM rfl flat
    (Atlas.coherent b) q j
end Oka.Grauert.ReducedFamily
