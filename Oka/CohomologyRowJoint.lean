module

public import Oka.CohomologyRowFamilies

/-! Simultaneous adapted strata for locally finite families, with no bound on either index set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 98000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {τ : Type} {A B : τ → HomologicalComplex (SheafOfModules.{0} X.R) c}

variable (t : ProperFamily f A)
include t

theorem ProperFamily.reindex (u : ι → ι)
    (e : ∀ R : ι → Set Y, LocallyFinite R → LocallyFinite (fun r => R (u r))) :
    LocallyFinite (fun p : τ × ι => projected f ((A p.1).X (u p.2))) :=
  locally_finite_product.mpr
    ⟨t.locally_finite.subset fun p => iUnion_subset fun r =>
      subset_iUnion (fun l => projected f ((A p).X l)) (u r),
      fun p => e _ (t.term p).locally_finite⟩

theorem ProperFamily.general : General Y (fun _ k z => ∀ p, GoodAt f (A p) k z) := by
  have h := fun p : τ × ι => (t.term p.1).proper p.2
  have m := fun p : τ × ι => (t.term p.1).coherent p.2
  have a := FibreMap.general_family (fun p : τ × ι => ((A p.1).sc p.2).f)
    (fun p => (t.term p.1).proper (c.prev p.2)) (fun p => (t.term p.1).coherent (c.prev p.2))
    h m (t.reindex c.prev fun _ => locally_finite_prev c) t.flatten
  have b := FibreMap.general_family (fun p : τ × ι => ((A p.1).sc p.2).g)
    h m (fun p => (t.term p.1).proper (c.next p.2)) (fun p => (t.term p.1).coherent (c.next p.2))
    t.flatten (t.reindex c.next fun _ => locally_finite_next c)
  exact (a.and b).mono fun _ _ _ w p r => ⟨w.1 (p,r),w.2 (p,r)⟩

theorem ProperFamily.together (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (B : ∀ n : P.Index, Stratum Y (P.level n.1) (P.piece n)),
      P.Compatible ∧ P.Adapted H ∧
        ∀ n, (B n).Regular ∧ ConnectedSpace (B n).space ∧
          AnalyticDimension.PureDim (B n).space.A univ (P.pieceDim n) ∧
          ∀ p, Adapted f (A p) (B n).map := by
  obtain ⟨P,B,b,w,u,e⟩ := t.general.pieces v
  exact ⟨P,B,b,w,fun n => ⟨u n,(B n).connected_space (P.piece_connected n),
    b.pure (B n),fun p => (t.term p).on_stratum (B n) (fun z h => e n z h p)⟩⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Row
