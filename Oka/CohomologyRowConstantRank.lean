module

public import Oka.CohomologyRowMapStrata
public import Oka.BundleMapResidueDimension

/-! Morphisms on row homology have locally free cokernel, kernel and image along the same stratum. -/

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

theorem corank_add (u : Adapted f K k) (w : Adapted f L k) (s : IsPullback j g f k) (v : K ⟶ L)
    (r : ι) (q : ℕ) (z : Z) :
    corank (directHomology j g v r q) z + ranks f v (k.base z) r q =
      profile f L (k.base z) r q := by
  let _ := w.terms.finite_homology (k.base z) r q
  rw [profile_eq]
  exact BundleMap.corank_balance (directHomology j g v r q) z
    (fibreHomology f v r q (k.base z)) (u.toFibreHomology s r q z) (w.toFibreHomology s r q z)
    (toFibreHomology_natural u w s v r q z)

variable (m : AdaptedMap f v k) (s : IsPullback j g f k)
include m s

theorem AdaptedMap.constant_rank (r : ι) (q : ℕ) :
    ConstantRank (Y := Z) (directHomology j g v r q) := by
  apply (constant_iff m.left.reduced (m.left.free s r q) (m.right.free s r q)).mpr
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (m.right.free s r q).locally_constant z] with w e
  apply Nat.add_right_cancel (m := ranks f v (k.base z) r q)
  rw [corank_add m.left m.right s,← m.constant w z,corank_add m.left m.right s,
    ← m.right.rank s,← m.right.rank s]
  exact e

theorem AdaptedMap.universal_rank (o : IsPullback a b f (i ≫ k)) (r : ι) (q : ℕ) :
    ConstantRank (Y := D) (directHomology a b v r q) :=
  (changeHomology m.left m.right s o v r q).constant (m.constant_rank s r q)
end Oka.Grauert.AnalyticSpace.Cohomology.Row
