module

public import Oka.FibreDimensionStrictTransform

/-! Strict transforms preserve pure dimension and irreducibility when the isomorphism locus is relatively dense. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

open Normalize

variable (u : IsModification f.hol) (a : AnalyticSubset Y.A D)
  (g : closure (D ∩ (isoOpen f.hol : Set Y)) = D)
include u a

theorem strict_dense_of_irreducible (r : Irreducible Y.A D)
    (w : (D ∩ (isoOpen f.hol : Set Y)).Nonempty) :
    closure (D ∩ (isoOpen f.hol : Set Y)) = D := by
  have e : D ∩ (isoOpen f.hol : Set Y) = D \ {y | ¬ IsoNear f.hol y} := by
    ext z
    change z ∈ D ∧ IsoNear f.hol z ↔ z ∈ D ∧ ¬ ¬ IsoNear f.hol z
    rw [not_not]
  rw [e]
  obtain ⟨y,h,k⟩ := w
  exact r.dense Y.atlas a u.analytic_exceptional (fun j => j h k)

include g

theorem strict_pure (n : ℕ) :
    PureDim Y.A D n ↔ PureDim X.A (strictTransform f D) n := by
  have l := dense_pure_iff (strict_analytic u a) (strict_proper u D)
    (strict_dense f D) (strict_single f D) n
  rwa [strict_image u,g] at l

theorem strict_irreducible :
    Irreducible Y.A D ↔ Irreducible X.A (strictTransform f D) := by
  have l := dense_irreducible (strict_analytic u a) (strict_proper u D)
    (strict_dense f D) (strict_single f D)
  rwa [strict_image u,g] at l

theorem strict_max (hy : y ∈ D) :
    IsGreatest (localDim X.A (strictTransform f D) '' (strictTransform f D ∩ Fiber f.base y))
      (localDim Y.A D y) := by
  have l := dense_max (strict_analytic u a) (strict_proper u D)
    (strict_dense f D) (fun z hz => (strict_single f D z hz).finite)
    (show y ∈ f.base '' strictTransform f D by rwa [strict_image u,g])
  rwa [strict_image u,g] at l

theorem strict_strata (d : WithBot ℕ∞) :
    locus Y.A D d = f.base '' locus X.A (strictTransform f D) d := by
  have l := dense_strata (strict_analytic u a) (strict_proper u D)
    (strict_dense f D) (fun z hz => (strict_single f D z hz).finite) d
  rwa [strict_image u,g] at l
end Oka.Grauert.AnalyticSpace.FibreDimension
