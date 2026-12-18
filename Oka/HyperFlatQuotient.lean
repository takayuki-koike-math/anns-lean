module

public import Oka.HyperFreeQuotient

/-! Stalkwise descent of flatness along an exact pair and a starting criterion at a zero stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 164000
open AnalyticSpace BaseChange Tensor BundleMap ComplexStalk StalkModule LocalRank
open Hyper.Exchange ComposableArrows
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {Y Z : AnalyticSpace} {A B M : SheafOfModules.{0} Y.R}
variable {f : A ⟶ B} {g : B ⟶ M} (t : (mk₂ f g).Exact)
variable {y : Y}

theorem flat_first {S : ShortComplex (SheafOfModules.{0} Y.R)}
    (s : S.ShortExact) (m : FlatAt Y.T Y.scalars S.X₂ y)
    (q : FlatAt Y.T Y.scalars S.X₃ y) :
    FlatAt Y.T Y.scalars S.X₁ y := by
  have := s.mono_f
  have := s.epi_g
  let _ : Module.Flat (Y.LocalRing y) (G Y.scalars S.X₂ y) := m
  let _ : Module.Flat (Y.LocalRing y) (G Y.scalars S.X₃ y) := q
  exact Perfect.flat_of_kernel (homAt S.f y) (homAt S.g y)
    (ComplexStalk.injective _ _ _) (ComplexStalk.onto _ _ _) (ComplexStalk.exact _ _ s.exact)

include t in
theorem previous_flat
    (m : FlatAt Y.T Y.scalars M y) (q : FlatAt Y.T Y.scalars (cokernel g) y) :
    FlatAt Y.T Y.scalars (cokernel f) y :=
  flat_first (consecutive_short t) m q

theorem flat_start (f : A ⟶ B) (h : Subsingleton (G Y.scalars B y)) :
    FlatAt Y.T Y.scalars (cokernel f) y := by
  have e : Subsingleton (G Y.scalars (cokernel f) y) :=
    (ComplexStalk.onto Y.scalars y (cokernel.π f)).subsingleton
  exact inferInstanceAs (Module.Flat (Y.LocalRing y) (G Y.scalars (cokernel f) y))
end Oka.Grauert.AnalyticSpace.Cohomology
