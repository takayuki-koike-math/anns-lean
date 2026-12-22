module

public import Oka.HyperRowRightExact
public import Oka.HyperFreeMiddle
public import Oka.BundleMapExact

/-! A flat second quotient at the image gives exactness after pullback. A free second quotient allows descent of freeness to the first quotient. -/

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

include t in
theorem pull_pair (k : Z ⟶ Y)
    (q : ∀ z, FlatAt Y.T Y.scalars (cokernel g) (k.base z)) :
    (mk₂ ((pull k).map f) ((pull k).map g)).Exact :=
  mapped_pair t (pull k) (BundleMap.pull_short k (consecutive_short t) q).mono_f

include t in
theorem previous_free
    (a : FiniteLocallyFree (Y := Y) A) (b : FiniteLocallyFree (Y := Y) B)
    (c : FiniteLocallyFree (Y := Y) M) (q : FiniteLocallyFree (Y := Y) (cokernel g)) :
    FiniteLocallyFree (Y := Y) (cokernel f) := by
  have h := (IsComplexSpace.of_space Y).stable_coherent.cokernel f a.coherent b.coherent
  exact ⟨h,fun y => BundleMap.free_left (consecutive_short t) h.1 (c.free y) (q.free y)⟩
end Oka.Grauert.AnalyticSpace.Cohomology
