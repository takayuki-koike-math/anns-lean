module

public import Oka.CohomologyRowProfile

/-! A single compatible filtration for every term and both indices of the fibre cohomology rows. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

structure Adapted (f : X ⟶ Y) (K : HomologicalComplex (SheafOfModules.{0} X.R) c)
    (k : Z ⟶ Y) : Prop where
  terms : ProperTerms f K
  reduced : ∀ z : Z, IsReduced (Z.LocalRing z)
  row : ∀ r, AdaptedComplex f (K.sc r) k

theorem ProperTerms.pieces (t : ProperTerms f K) (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ n, (A n).Regular ∧ ConnectedSpace (A n).space ∧
          AnalyticDimension.PureDim (A n).space.A univ (P.pieceDim n) ∧
          Adapted f K (A n).map := by
  obtain ⟨P,A,b,w,u,e⟩ := t.general.pieces v
  refine ⟨P,A,b,w,fun n => ⟨u n,(A n).connected_space (P.piece_connected n),
    b.pure (A n),t,(A n).reduced_space,fun r => ?_⟩⟩
  exact ⟨along (K.sc r).f (t.proper (c.prev r)) (t.coherent (c.prev r))
            (t.proper r) (t.coherent r) (OpenPart.inclusion (A n).domain)
            (fun z => (e n _ z.property r).1),
    along (K.sc r).g (t.proper r) (t.coherent r)
      (t.proper (c.next r)) (t.coherent (c.next r)) (OpenPart.inclusion (A n).domain)
      (fun z => (e n _ z.property r).2)⟩

theorem ProperTerms.strata (t : ProperTerms f K) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted (profile f K) ∧
        ∀ n, (A n).Regular ∧ ConnectedSpace (A n).space ∧
          AnalyticDimension.PureDim (A n).space.A univ (P.pieceDim n) ∧
          Adapted f K (A n).map :=
  t.pieces t.stratified

theorem Adapted.term (u : Adapted f K k) (r : ι) : ∀ z, OnBase f (K.X r) k z :=
  (u.row r).right.source
end Oka.Grauert.AnalyticSpace.Cohomology.Row
