module

public import Oka.HyperWindowIso
public import Oka.HyperComplexGeneric

/-! A square meeting only the good locus has cohomology bundles in all degrees, with the same result on every brutal prefix after pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 103000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable (s : IsPullback j g f k) (h : ∀ z, k.base z ∉ complexException f K)

theorem pull_of_near {M : SheafOfModules.{0} Y.R} (k : Z ⟶ Y)
    (c : Coherent Y.R M) (w : ∀ z, ∃ r, LocalRank.FreeNear M (k.base z) r) :
    FiniteLocallyFree (Y := Z) ((pull k).obj M) := by
  refine ⟨BaseChange.coherent_pull k c,fun z => ?_⟩
  let _ := (k.stalkMap z).toAlgebra
  let _ : Module.Free (Y.LocalRing (k.base z)) (G Y.scalars M (k.base z)) :=
    (LocalRank.free_iff Y.T Y.scalars M _ c).mpr (w z)
  exact Module.Free.of_equiv (scalarExtension k z M)

include t s h

theorem changed_bundles (n : ℤ) :
    FiniteLocallyFree (Y := Z) (originalGroup g (changed j K) n) := by
  have := complex_change t s h n
  exact (pull_of_near k (original_coherent f K t.proper t.coherent n)
    (fun z => original_free_near t (h z) n)).of_iso (asIso (hyperChange s K n))

theorem changed_prefix_bundles (m n : ℤ) :
    FiniteLocallyFree (Y := Z) (originalGroup g (prefixTo (changed j K) m) n) := by
  have := prefix_comparison t s h m n
  have u : Coherent Y.R (originalGroup f (prefixTo K m) n) :=
    window_grauert (f := f) (K := K) t.proper t.coherent _ _ n
  let e := asIso (hyperChange s (prefixTo K m) n)
  let v := (directCoh g.lift.σ n).mapIso (mapWindow (pull j) K ((-m : ℤ) : EInt) ⊤)
  exact (pull_of_near k u (fun z => prefix_free_near t (h z) m n)).of_iso (e ≪≫ v)
end Oka.Grauert.AnalyticSpace.Cohomology
