module

public import Oka.CohomologyRowStrata

/-! Simultaneous connected smooth pieces for any finite collection of coefficient complexes and a stratified invariant. -/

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

def GoodAt (f : X ⟶ Y) (K : HomologicalComplex (SheafOfModules.{0} X.R) c)
    (k : Z ⟶ Y) (z : Z) :=
  ∀ r, AdaptedAt f (K.sc r).f k z ∧ AdaptedAt f (K.sc r).g k z

theorem ProperTerms.on_stratum (t : ProperTerms f K) {E U : Set Y}
    (A : Stratum Y E U) (e : ∀ z ∈ A.domain, GoodAt f K A.inclusion z) :
    Adapted f K A.map :=
  ⟨t,A.reduced_space,fun r =>
    ⟨along (K.sc r).f (t.proper (c.prev r)) (t.coherent (c.prev r))
      (t.proper r) (t.coherent r) (OpenPart.inclusion A.domain) (fun z => (e _ z.property r).1),
     along (K.sc r).g (t.proper r) (t.coherent r)
      (t.proper (c.next r)) (t.coherent (c.next r)) (OpenPart.inclusion A.domain)
      (fun z => (e _ z.property r).2)⟩⟩

theorem together {J : Type} [Finite J]
    {A : J → HomologicalComplex (SheafOfModules.{0} X.R) c}
    (t : ∀ j, ProperTerms f (A j)) (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (B : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ n, (B n).Regular ∧ ConnectedSpace (B n).space ∧
          AnalyticDimension.PureDim (B n).space.A univ (P.pieceDim n) ∧
          ∀ j, Adapted f (A j) (B n).map := by
  have g := General.all (X := Y) (G := fun j _ k z => GoodAt f (A j) k z) (fun j => (t j).general)
  obtain ⟨P,B,b,w,u,e⟩ := g.pieces v
  exact ⟨P,B,b,w,fun n => ⟨u n,(B n).connected_space (P.piece_connected n),
    b.pure (B n),fun j => (t j).on_stratum (B n) (fun z h => e n z h j)⟩⟩

theorem pair (t : ProperTerms f K) (l : ProperTerms f L) (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (B : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ n, (B n).Regular ∧ ConnectedSpace (B n).space ∧
          AnalyticDimension.PureDim (B n).space.A univ (P.pieceDim n) ∧
          Adapted f K (B n).map ∧ Adapted f L (B n).map := by
  obtain ⟨P,B,b,w,u,e⟩ := (t.general.and l.general).pieces v
  exact ⟨P,B,b,w,fun n => ⟨u n,(B n).connected_space (P.piece_connected n),
    b.pure (B n),t.on_stratum (B n) (fun z h => (e n z h).1),
    l.on_stratum (B n) (fun z h => (e n z h).2)⟩⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Row
