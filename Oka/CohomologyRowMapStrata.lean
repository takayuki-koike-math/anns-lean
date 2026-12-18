module

public import Oka.CohomologyRowTests
public import Oka.CohomologyRowTogether

/-! Simultaneous stratification for terms, cohomology and the ranks induced by a chain map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 87000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Block
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {v : K ⟶ L}

structure AdaptedMap (f : X ⟶ Y) (v : K ⟶ L) (k : Z ⟶ Y) : Prop where
  left : Adapted f K k
  right : Adapted f L k
  constant : ∀ z w : Z, ranks f v (k.base z) = ranks f v (k.base w)

theorem map_strata (t : ProperTerms f K) (l : ProperTerms f L) (v : K ⟶ L) (h : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (B : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ n, (B n).Regular ∧ ConnectedSpace (B n).space ∧
          AnalyticDimension.PureDim (B n).space.A univ (P.pieceDim n) ∧
          AdaptedMap f v (B n).map := by
  obtain ⟨P,B,b,w,e⟩ := pair t l (h.pair (ranks_stratified t l v))
  refine ⟨P,B,b,?_,?_⟩
  · intro i y a
    exact (w i y a).mono fun _ p q => congrArg Prod.fst (p q)
  · intro n
    obtain ⟨r,c,d,u,u'⟩ := e n
    exact ⟨r,c,d,u,u',fun z w' => congrArg Prod.snd (w.constant n
      ((B n).range_map.le (mem_range_self z)) ((B n).range_map.le (mem_range_self w')))⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Row
