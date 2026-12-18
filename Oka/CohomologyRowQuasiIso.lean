module

public import Oka.CohomologyRowHomologySquare
public import Oka.BundleMapResidueChange
public import Oka.CohomologyRowQuasiTest

/-! A map between rows is a quasi-isomorphism if and only if it is so on all original fibres of that base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 52000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {v : K ⟶ L}

variable (u : Adapted f K k) (w : Adapted f L k) (s : IsPullback j g f k)
include u w s

theorem direct_iso_iff (v : K ⟶ L) (r : ι) (q : ℕ) :
    IsIso (directHomology j g v r q) ↔
      ∀ z : Z, IsIso (fibreHomology f v r q (k.base z)) :=
  (iso_iff_residue (Y := Z) (v := directHomology j g v r q) (u.free s r q) (w.free s r q)).trans
    (forall_congr' fun z => BundleMap.square_iff (toFibreHomology_natural u w s v r q z))

theorem quasi (v : K ⟶ L) (q : ℕ) :
    QuasiIso (directMap j g v q) ↔ ∀ z : Z, QuasiIso (fibreMap f v q (k.base z)) :=
  quasi_iff_all (U := fun z : Z => fibre f K q (k.base z))
    (V := fun z : Z => fibre f L q (k.base z))
    (directMap j g v q) (fun z : Z => fibreMap f v q (k.base z))
    (fun r => direct_iso_iff u w s v r q)

end Oka.Grauert.AnalyticSpace.Cohomology.Row
