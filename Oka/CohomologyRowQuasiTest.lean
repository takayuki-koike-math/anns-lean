module

public import Oka.CohomologyRowInduced

/-! Testing a quasi-isomorphism degree by degree in a family of target complexes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 68000
open HomologicalComplex
open scoped ENat
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
variable {ι : Type} {c : ComplexShape ι} {K L : HomologicalComplex C c}
variable {U V : HomologicalComplex D c} {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

theorem quasi_iff_all {J : Type} {U V : J → HomologicalComplex D c}
    (v : K ⟶ L) (w : ∀ j, U j ⟶ V j)
    (e : ∀ r, IsIso (homologyMap v r) ↔ ∀ j, IsIso (homologyMap (w j) r)) :
    QuasiIso v ↔ ∀ j, QuasiIso (w j) := by
  have h (r : ι) : QuasiIsoAt v r ↔ ∀ j, QuasiIsoAt (w j) r :=
    (quasiIsoAt_iff_isIso_homologyMap v r).trans ((e r).trans
      (forall_congr' fun j => (quasiIsoAt_iff_isIso_homologyMap (w j) r).symm))
  exact (quasiIso_iff v).trans ((forall_congr' h).trans
    (forall_comm.trans (forall_congr' fun j => (quasiIso_iff (w j)).symm)))
end Oka.Grauert.AnalyticSpace.Cohomology.Row
