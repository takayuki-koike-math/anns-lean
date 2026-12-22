module

public import Oka.HyperChangeSequence
public import Oka.AnalyticSpaceBaseFlat

/-! Exactness after pullback, pointwise either by flatness of the base change or flatness of the adjacent quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 103000
open AnalyticSpace BaseChange Tensor BundleMap ComplexStalk StalkModule LocalRank
open RegularSequence
open Hyper.Exchange ComposableArrows
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {Y Z : AnalyticSpace} {A B M : SheafOfModules.{0} Y.R}
variable {f : A ⟶ B} {g : B ⟶ M} (t : (mk₂ f g).Exact)
variable (k : Z ⟶ Y)

theorem mono_mixed {S : ShortComplex (SheafOfModules.{0} Y.R)}
    (s : S.ShortExact)
    (h : ∀ z, BaseChange.FlatAt k z ∨ LocalRank.FlatAt Y.T Y.scalars S.X₃ (k.base z)) :
    Mono ((pull k).map S.f) := by
  have := s.mono_f
  have := s.epi_g
  apply (RegularSequence.monic Z.scalars _).mpr
  intro z
  apply BundleMap.pull_injective k z S.f
  intro alg
  rcases h z with h|h
  · let _ : Module.Flat (Y.LocalRing (k.base z)) (Z.LocalRing z) := h
    exact Module.Flat.lTensor_preserves_injective_linearMap (homAt S.f (k.base z))
      (ComplexStalk.injective _ _ _)
  · let _ : Module.Flat (Y.LocalRing (k.base z)) (G Y.scalars S.X₃ (k.base z)) := h
    exact Perfect.pure_of_flat (homAt S.f (k.base z)) (homAt S.g (k.base z))
      (ComplexStalk.injective _ _ _) (ComplexStalk.onto _ _ _) (ComplexStalk.exact _ _ s.exact) _

include t in
theorem mixed_pair
    (h : ∀ z, BaseChange.FlatAt k z ∨ LocalRank.FlatAt Y.T Y.scalars (cokernel g) (k.base z)) :
    (mk₂ ((pull k).map f) ((pull k).map g)).Exact :=
  mapped_pair t (pull k) (mono_mixed k (consecutive_short t) h)

theorem mixed_sequence {S : Exchange.Row (SheafOfModules.{0} Y.R)} (u : S.Exact)
    (h : ∀ z, BaseChange.FlatAt k z ∨ FlatSequenceAt S (k.base z)) :
    (S.map (pull k)).Exact where
  left n m e := mixed_pair (u.left n m e) k (fun z => (h z).imp_right fun p => p.f u m)
  middle n := mixed_pair (u.middle n) k (fun z => (h z).imp_right fun p => p.g u n)
  right n m e := mixed_pair (u.right n m e) k (fun z => (h z).imp_right fun p => p.δ u n m e)
end Oka.Grauert.AnalyticSpace.Cohomology
