module

public import Oka.CohomologyRowCompare
public import Oka.CohomologyRowQuasiIso

/-! Quasi-isomorphism of each row after arbitrary base change, tested on original fibres over the image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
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
variable {d : T ⟶ W}

variable (u : Adapted f K k) (w : Adapted f L k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
include u w s o

theorem universal_iso_iff (v : K ⟶ L) (r : ι) (q : ℕ) :
    IsIso (directHomology a b v r q) ↔
      ∀ y : D, IsIso (fibreHomology f v r q (k.base (i.base y))) :=
  ((changeHomology u w s o v r q).iso_iff (u.free s r q) (w.free s r q)).trans
    (forall_congr' fun y => BundleMap.square_iff (toFibreHomology_natural u w s v r q (i.base y)))

theorem universal_quasi (v : K ⟶ L) (q : ℕ) :
    QuasiIso (directMap a b v q) ↔ ∀ y : D, QuasiIso (fibreMap f v q (k.base (i.base y))) :=
  quasi_iff_all (U := fun y : D => fibre f K q (k.base (i.base y)))
    (V := fun y : D => fibre f L q (k.base (i.base y)))
    (directMap a b v q) (fun y : D => fibreMap f v q (k.base (i.base y)))
    (fun r => universal_iso_iff u w s o v r q)

theorem quasi_pull (v : K ⟶ L) (q : ℕ) (h : QuasiIso (directMap j g v q)) :
    QuasiIso (directMap a b v q) :=
  (universal_quasi u w s o v q).mpr fun _ => (quasi u w s v q).mp h _

theorem quasi_pull_iff (v : K ⟶ L) (q : ℕ) (p : Function.Surjective i.base) :
    QuasiIso (directMap a b v q) ↔ QuasiIso (directMap j g v q) := by
  refine ⟨fun h => (quasi u w s v q).mpr ?_,quasi_pull u w s o v q⟩
  intro z
  obtain ⟨y,rfl⟩ := p z
  exact (universal_quasi u w s o v q).mp h y
end Oka.Grauert.AnalyticSpace.Cohomology.Row
