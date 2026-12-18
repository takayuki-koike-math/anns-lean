module

public import Oka.FlatFamilyGeneric
public import Oka.FlatFamilyReduced

/-! Grauert's theorem on constant fibre dimension and numerical tests on reduced analytic spaces. -/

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

abbrev higher (q : ℕ) := Parameter.image (liftReduced g) M q

theorem constant_iff (q : ℕ) (p : Y) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, h g M b q y = r) ↔
      LocalRank.FreeNear (higher g M q) p r ∧ Function.Bijective (beta g M a b q p) :=
  FlatFamily.constant_iff (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM
    rfl flat (Atlas.coherent b) (fun _ _ _ e => e) q p r

theorem dimension_succ (q : ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, h g M b (q+1) y = h g M b (q+1) p) ↔
      Function.Surjective (beta g M a b (q+1) p) ∧ Function.Surjective (beta g M a b q p) :=
  FlatFamily.dimension_succ (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM
    rfl flat (Atlas.coherent b) (fun _ _ _ e => e) q p

theorem base_iff_partial (q : ℕ) (p : Y) :
    Function.Surjective (beta g M a b q p) ↔
      ∀ᶠ y in 𝓝 p, Perfect.partialEuler (h g M b) q y = Perfect.partialEuler (h g M b) q p :=
  FlatFamily.base_iff_partial (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM
    rfl flat (Atlas.coherent b) (fun _ _ _ e => e) q p

theorem tail_constancy (q : ℕ) (p : Y) :
    (∀ i ≥ q, Function.Bijective (beta g M a b i p)) ↔
      ∀ᶠ y in 𝓝 p, ∀ i > q, h g M b i y = h g M b i p :=
  FlatFamily.tail_constancy (liftReduced g) b.scalars a.scalars a b (properSupport_of_proper hf M) hM
    rfl flat (Atlas.coherent b) (fun _ _ _ e => e) q p
end Oka.Grauert.ReducedFamily
