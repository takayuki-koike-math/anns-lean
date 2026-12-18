module

public import Oka.CohomologyRowConstantRank
public import Oka.BundleMapChangeImage

/-! Numerical ranks of the kernel, image and cokernel on homology after every further base change. -/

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

variable (m : AdaptedMap f v k) (s : IsPullback j g f k)
include m s

theorem AdaptedMap.image_rank (r : ι) (q : ℕ) (z : Z) :
    fibreRank (Abelian.image (directHomology j g v r q)) z = ranks f v (k.base z) r q := by
  have h := (m.constant_rank s r q).rank_corank z
  rw [m.right.rank s,← corank_add m.left m.right s v, Nat.add_comm] at h
  exact Nat.add_right_cancel h.symm

variable (o : IsPullback a b f (i ≫ k))
include o

theorem AdaptedMap.image_pull (r : ι) (q : ℕ) (y : D) :
    fibreRank (Abelian.image (directHomology a b v r q)) y = ranks f v (k.base (i.base y)) r q :=
  (size_iso (Y := D)
    ((changeHomology m.left m.right s o v r q).images (m.constant_rank s r q)).symm y).trans
    ((size_pull i _ y).trans (m.image_rank s r q _))

theorem AdaptedMap.kernel_pull (r : ι) (q : ℕ) (y : D) :
    fibreRank (kernel (directHomology a b v r q)) y + ranks f v (k.base (i.base y)) r q =
      profile f K (k.base (i.base y)) r q := by
  rw [← m.image_pull s o,← (m.universal_rank s o r q).rank_nullity,m.left.universal_rank s o]

theorem AdaptedMap.cokernel_pull (r : ι) (q : ℕ) (y : D) :
    ranks f v (k.base (i.base y)) r q + corank (directHomology a b v r q) y =
      profile f L (k.base (i.base y)) r q := by
  rw [← m.image_pull s o,← (m.universal_rank s o r q).rank_corank,m.right.universal_rank s o]
end Oka.Grauert.AnalyticSpace.Cohomology.Row
