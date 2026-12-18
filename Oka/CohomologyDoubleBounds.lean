module

public import Oka.CohomologyDoubleActive

/-! A uniform finite support, one-fibre acyclicity, and persistence under every nonempty base change. -/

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

variable (u : Good f A k) (s : IsPullback j g f k)
include u s

theorem Good.bound [ConnectedSpace Z] :
    ∃ F : Set (τ × ι × ℕ), F.Finite ∧
      ∀ {T D : AnalyticSpace} {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z},
        IsPullback a b f (i ≫ k) → ∀ p r q, (p,r,q) ∉ F → (higher a b A r q).ExactAt p := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  refine ⟨support f A (k.base z),support_finite u.family _,?_⟩
  intro T D a b i o p r q e
  refine (u.exact_iff s o p r q).mpr fun y => (zero_iff u.family _ _ _ _).mp ?_
  rw [u.constant s (i.base y) z]
  exact not_not.mp e

theorem Good.acyclic [PreconnectedSpace Z] [Nonempty D] (o : IsPullback a b f (i ≫ k)) (z : Z)
    (r : ι) (q : ℕ) :
    (higher a b A r q).Acyclic ↔ (vector f A r q (k.base z)).Acyclic := by
  rw [acyclic_iff,acyclic_iff]
  exact forall_congr' fun p => u.one_fibre s o z p r q

theorem Good.nonzero [PreconnectedSpace Z] [Nonempty D] (o : IsPullback a b f (i ≫ k)) (z : Z)
    (p : τ) (r : ι) (q : ℕ) :
    ¬ IsZero ((higher a b A r q).homology p) ↔ (p,r,q) ∈ support f A (k.base z) :=
  not_congr ((exactAt_iff_isZero_homology _ _).symm.trans
    ((u.one_fibre s o z p r q).trans (zero_iff u.family _ _ _ _).symm))
end Oka.Grauert.AnalyticSpace.Cohomology.Double
