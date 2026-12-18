module

public import Oka.CohomologyRowTables

/-! Joint strata for both differentials of a commuting double complex without a global degree bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 90000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

structure Good (f : X ⟶ Y) (A : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d) (k : Z ⟶ Y) : Prop where
  family : ProperFamily f A.X
  incoming : ∀ p, Row.AdaptedMap f (A.d (d.prev p) p) k
  outgoing : ∀ p, Row.AdaptedMap f (A.d p (d.next p)) k

theorem Good.row (u : Good f A k) (p : τ) : Row.Adapted f (A.X p) k :=
  (u.outgoing p).left

theorem previous (t : ProperFamily f A.X) :
    ProperFamily f (fun p => A.X (d.prev p)) :=
  ⟨fun _ => t.term _,locally_finite_prev d t.locally_finite⟩

theorem adjacent (t : ProperFamily f A.X) :
    Stratified Y (fun y => ((fun p => ranks f (A.d (d.prev p) p) y),
      fun p => ranks f (A.d p (d.next p)) y)) :=
  ((previous t).maps t.term (fun p => A.d (d.prev p) p)).pair
    (t.maps (B := fun p => A.X (d.next p)) (fun _ => t.term _) (fun p => A.d p (d.next p)))

theorem strata (t : ProperFamily f A.X) (h : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (B : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ n, (B n).Regular ∧ ConnectedSpace (B n).space ∧
          AnalyticDimension.PureDim (B n).space.A univ (P.pieceDim n) ∧
          Good f A (B n).map := by
  obtain ⟨P,B,b,w,e⟩ := t.together (h.pair (adjacent t))
  refine ⟨P,B,b,fun n y a => (w n y a).mono fun _ l v => congrArg Prod.fst (l v),?_⟩
  intro n
  obtain ⟨r,c,d',u⟩ := e n
  have v (x y : (B n).space) := congrArg Prod.snd (w.constant n
    ((B n).range_map.le (mem_range_self x)) ((B n).range_map.le (mem_range_self y)))
  exact ⟨r,c,d',t,fun p => ⟨u _,u _,fun x y => congrFun (congrArg Prod.fst (v x y)) p⟩,
    fun p => ⟨u _,u _,fun x y => congrFun (congrArg Prod.snd (v x y)) p⟩⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Double
