module

public import Oka.CohomologyRowActive

/-! On one connected piece a single fibre gives the exact finite set of nonzero bidegrees on all nonempty test spaces. -/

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

variable [PreconnectedSpace Z] (u : Adapted f K k) (z : Z)
include u

theorem Adapted.off (o : IsPullback a b f (i ≫ k)) (r : ι) (q : ℕ)
    (v : (r,q) ∉ active f K (k.base z)) :
    IsZero ((direct a b K q).X r) := by
  have h := u.terms.proper r
  have m := u.terms.coherent r
  apply (OnBase.vanish_iff h m (OnBase.restrict h m i (fun _ => u.term r _)) o q).mpr
  intro y
  exact (congrFun (OnBase.constant h m (u.term r) (i.base y) z) q).trans (not_not.mp v)

theorem Adapted.nonzero_iff [Nonempty D] (o : IsPullback a b f (i ≫ k)) (r : ι) (q : ℕ) :
    ¬ IsZero ((direct a b K q).X r) ↔ (r,q) ∈ active f K (k.base z) := by
  refine ⟨fun n => Classical.byContradiction fun v => n (u.off z o r q v),fun v l => ?_⟩
  obtain ⟨y⟩ := (inferInstance : Nonempty D)
  have h := u.terms.proper r
  have m := u.terms.coherent r
  have w := (OnBase.vanish_iff h m (OnBase.restrict h m i (fun _ => u.term r _)) o q).mp l y
  exact v ((congrFun (OnBase.constant h m (u.term r) z (i.base y)) q).trans w)

omit [PreconnectedSpace Z] in
theorem Adapted.bound [ConnectedSpace Z] :
    ∃ F : Set (ι × ℕ), F.Finite ∧
      ∀ {T D : AnalyticSpace} {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z},
        IsPullback a b f (i ≫ k) → ∀ r q, (r,q) ∉ F → IsZero ((direct a b K q).X r) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty Z)
  exact ⟨_,u.terms.active_finite (k.base w),fun o => u.off w o⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Row
