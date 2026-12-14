module

public import ANNS.ChapterI.SubdivisionVertexNaturality
public import ANNS.ChapterI.SubdivisionBarycenterEstimate
public import Mathlib.Geometry.Convex.ConvexSpace.ToSSet

/-! # Mathlib barycenters as the actual subdivision centers

The centers use mathlib's standard-simplex convex combination. Their
coordinate average formula and affine naturality are proved here.
The vertex description also maps to mathlib's affine simplicial set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Convexity
open scoped Simplicial BigOperators Classical

namespace ANNS.SubdivisionAffine

open SimplicialChains
universe u
variable (V : Type u) [ConvexSpace ℝ V]

def center (n : ℕ) (v : Fin (n+1) → V) : V :=
  (StdSimplex.barycenter (K := ℝ) (M := Fin (n+1))).iConvexComb v

theorem center_zero (v : Fin 1 → V) : center V 0 v=v 0 := by
  simp [center]

def toAffine : VertexTuples.simplicial V ⟶ ConvexSpace.toSSet ℝ V where
  app _ := TypeCat.ofHom StdSimplex.affineMapMk
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply StdSimplex.affineMap_ext
    intro i
    simp [VertexTuples.simplicial,ConvexSpace.toSSet,StdSimplex.affineMapMk_apply,
      ConvexSpace.AffineMap.comp_apply]
    rfl

theorem toAffine_apply (n : ℕ) (v : Fin (n+1) → V) :
    (toAffine V).app (Opposite.op ⦋n⦌) v=StdSimplex.affineMapMk v := rfl

variable {V} {W : Type u} [ConvexSpace ℝ W]

theorem map_center (f : ConvexSpace.AffineMap ℝ V W) (n : ℕ) (v : Fin (n+1) → V) :
    f (center V n v)=center W n (f ∘ v) :=
  f.isAffineMap.map_iConvexComb _ v

theorem subdivision_naturality (f : ConvexSpace.AffineMap ℝ V W)
    (n : ℕ) (x : VertexTuples.Chains V n) :
    pushforward (VertexTuples.map f) n (VertexTuples.subdivision V (center V) n x)=
      VertexTuples.subdivision W (center W) n (pushforward (VertexTuples.map f) n x) :=
  VertexTuples.pushforward_subdivision f (center V) (center W) (map_center f) n x

theorem correction_naturality (f : ConvexSpace.AffineMap ℝ V W)
    (n : ℕ) (x : VertexTuples.Chains V n) :
    pushforward (VertexTuples.map f) (n+1) (VertexTuples.correction V (center V) n x)=
      VertexTuples.correction W (center W) n (pushforward (VertexTuples.map f) n x) :=
  VertexTuples.pushforward_correction f (center V) (center W) (map_center f) n x

variable (J : Type u) [Fintype J]

def coordinates (v : StdSimplex ℝ J) : J → ℝ := v.weights

theorem center_coordinates (n : ℕ) (v : Fin (n+1) → StdSimplex ℝ J) :
    coordinates J (center (StdSimplex ℝ J) n v)=
      SubdivisionGeometry.average n (coordinates J ∘ v) := by
  funext j
  change ((StdSimplex.barycenter (K := ℝ) (M := Fin (n+1))).iConvexComb v).weights j=_
  rw [combination_weights]
  simp only [StdSimplex.weights_barycenter_apply,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
    SubdivisionGeometry.average,Pi.smul_apply,Finset.sum_apply,Function.comp_apply,
    coordinates,smul_eq_mul,Finset.mul_sum]

end ANNS.SubdivisionAffine
