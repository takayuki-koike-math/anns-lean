module

public import Oka.HyperComplexLayers
public import Oka.CohomologyRowStrata

/-! A common analytic stratification for the E₂ rows, every prefix and the full abutment. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 182000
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
variable {α : Type} {H : Y → α}

structure AdaptedPlus (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (k : Z ⟶ Y) : Prop where
  rows : Row.Adapted f K.obj k
  groups : ∀ z, ComplexOn f K k z

def PlusAt (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (k : Z ⟶ Y) (z : Z) :=
  (∀ r, AdaptedAt f (K.obj.sc r).f k z ∧ AdaptedAt f (K.obj.sc r).g k z) ∧ ComplexOn f K k z

include t

theorem plus_general : General Y (fun _ k z => PlusAt f K k z) :=
  t.general.and (complex_general t)

theorem adapt_plus {E U : Set Y} (A : Stratum Y E U)
    (v : ∀ z ∈ A.domain, PlusAt f K A.inclusion z) :
    AdaptedPlus f K A.map := by
  refine ⟨⟨t,A.reduced_space,fun r => ?_⟩,
    ComplexOn.restrict t (OpenPart.inclusion A.domain) (fun z => (v _ z.property).2)⟩
  exact ⟨along (K.obj.sc r).f (t.proper _) (t.coherent _) (t.proper r) (t.coherent r)
      (OpenPart.inclusion A.domain) (fun z => ((v _ z.property).1 r).1),
    along (K.obj.sc r).g (t.proper r) (t.coherent r) (t.proper _) (t.coherent _)
      (OpenPart.inclusion A.domain) (fun z => ((v _ z.property).1 r).2)⟩

theorem complex_pieces (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ n, (A n).Regular ∧ ConnectedSpace (A n).space ∧
          AnalyticDimension.PureDim (A n).space.A univ (P.pieceDim n) ∧
          AdaptedPlus f K (A n).map := by
  obtain ⟨P,A,b,w,u,e⟩ := (plus_general t).pieces v
  exact ⟨P,A,b,w,fun n => ⟨u n,(A n).connected_space (P.piece_connected n),
    b.pure (A n),adapt_plus t (A n) (e n)⟩⟩

theorem complex_strata :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted (Row.profile f K.obj) ∧
        ∀ n, (A n).Regular ∧ ConnectedSpace (A n).space ∧
          AnalyticDimension.PureDim (A n).space.A univ (P.pieceDim n) ∧
          AdaptedPlus f K (A n).map :=
  complex_pieces t t.stratified
end Oka.Grauert.AnalyticSpace.Cohomology
