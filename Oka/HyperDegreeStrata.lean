module

public import Oka.HyperDegreeResidue
public import Oka.HyperComplexStrata

/-! Compatible analytic strata giving simultaneous universal comparison in all degrees below a prescribed bound, or in every degree for locally finite supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 109000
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
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}

include p l in
theorem strata_below (m : ℤ) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ r : P.Index, Stratum Y (P.level r.1) (P.piece r)),
      P.Compatible ∧ P.Adapted (fun y (n : Set.Iio m) => fibreSize f K y n.val) ∧
        ∀ r, (A r).Regular ∧ ConnectedSpace (A r).space ∧
          AnalyticDimension.PureDim (A r).space.A univ (P.pieceDim r) ∧
          ∀ n < m, UniversalDegree f K (A r).map n := by
  obtain ⟨P,A,e,b,w⟩ := complex_pieces (prefix_terms p l m) (stratified_below p l m)
  refine ⟨P,A,e,b,fun r => ?_⟩
  obtain ⟨h,c,d,u⟩ := w r
  exact ⟨h,c,d,fun _ v => universal_below p l u.groups v⟩

include t in
theorem strata_all :
    ∃ (P : AnalyticFiltration Y) (A : ∀ r : P.Index, Stratum Y (P.level r.1) (P.piece r)),
      P.Compatible ∧ P.Adapted (fun y => (Row.profile f K.obj y, fibreSize f K y)) ∧
        ∀ r, (A r).Regular ∧ ConnectedSpace (A r).space ∧
          AnalyticDimension.PureDim (A r).space.A univ (P.pieceDim r) ∧
          Row.Adapted f K.obj (A r).map ∧ ∀ n, UniversalDegree f K (A r).map n := by
  obtain ⟨P,A,e,b,w⟩ := complex_pieces t (t.stratified.pair (fibre_stratified t))
  refine ⟨P,A,e,b,fun r => ?_⟩
  obtain ⟨h,c,d,u⟩ := w r
  exact ⟨h,c,d,u.rows,ComplexOn.universal t u.groups⟩
end Oka.Grauert.AnalyticSpace.Cohomology
