module

public import Oka.HyperComplexStrata
public import Oka.ConstructibleProduct

/-! A simultaneous filtration for finitely many different proper families of complexes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 159000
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
variable {ι : Type} [Finite ι] {B : ι → AnalyticSpace} {p : ∀ a, B a ⟶ Y}
variable {M : ∀ a, CochainComplex.Plus (SheafOfModules.{0} (B a).R)}
variable (r : ∀ a, ProperTerms (p a) (M a).obj)

include r

theorem joint_pieces (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ n, (A n).Regular ∧ ConnectedSpace (A n).space ∧
          AnalyticDimension.PureDim (A n).space.A univ (P.pieceDim n) ∧
          ∀ a, AdaptedPlus (p a) (M a) (A n).map := by
  have l := General.all (G := fun a _ k z => PlusAt (p a) (M a) k z)
    (fun a => plus_general (r a))
  obtain ⟨P,A,b,w,u,e⟩ := l.pieces v
  exact ⟨P,A,b,w,fun n => ⟨u n,(A n).connected_space (P.piece_connected n),
    b.pure (A n),fun a => adapt_plus (r a) (A n) (fun z h => e n z h a)⟩⟩

theorem joint_strata :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted (fun y a => Row.profile (p a) (M a).obj y) ∧
        ∀ n, (A n).Regular ∧ ConnectedSpace (A n).space ∧
          AnalyticDimension.PureDim (A n).space.A univ (P.pieceDim n) ∧
          ∀ a, AdaptedPlus (p a) (M a) (A n).map :=
  joint_pieces r (Stratified.tuple (J := fun a => Row.profile (p a) (M a).obj)
    (fun a => (r a).stratified))
end Oka.Grauert.AnalyticSpace.Cohomology
