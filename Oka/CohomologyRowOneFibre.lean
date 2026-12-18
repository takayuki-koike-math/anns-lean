module

public import Oka.CohomologyRowMapStrata
public import Oka.CohomologyRowExact

/-! Testing a quasi-isomorphism on every nonempty further base at one point of the stratum. -/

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

variable [PreconnectedSpace Z] (m : AdaptedMap f v k) (s : IsPullback j g f k)
include m s

theorem AdaptedMap.iso_constant (z w : Z) (r : ι) (q : ℕ) :
    IsIso (fibreHomology f v r q (k.base z)) ↔ IsIso (fibreHomology f v r q (k.base w)) := by
  rw [fibre_iso_iff m.left.terms m.right.terms,fibre_iso_iff m.left.terms m.right.terms,
    m.constant z w,m.left.profile_constant s z w,m.right.profile_constant s z w]

theorem AdaptedMap.quasi_constant (z w : Z) (q : ℕ) :
    QuasiIso (fibreMap f v q (k.base z)) ↔ QuasiIso (fibreMap f v q (k.base w)) := by
  rw [fibre_quasi_iff m.left.terms m.right.terms,fibre_quasi_iff m.left.terms m.right.terms,
    m.constant z w,m.left.profile_constant s z w,m.right.profile_constant s z w]

variable [Nonempty D] (o : IsPullback a b f (i ≫ k))
include o

theorem AdaptedMap.one_iso (z : Z) (r : ι) (q : ℕ) :
    IsIso (directHomology a b v r q) ↔ IsIso (fibreHomology f v r q (k.base z)) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty D)
  exact (universal_iso_iff m.left m.right s o v r q).trans
    ⟨fun h => (m.iso_constant s _ z r q).mp (h y),fun h _ => (m.iso_constant s _ z r q).mpr h⟩

theorem AdaptedMap.one_fibre (z : Z) (q : ℕ) :
    QuasiIso (directMap a b v q) ↔ QuasiIso (fibreMap f v q (k.base z)) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty D)
  exact (universal_quasi m.left m.right s o v q).trans
    ⟨fun h => (m.quasi_constant s _ z q).mp (h y),fun h _ => (m.quasi_constant s _ z q).mpr h⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Row
