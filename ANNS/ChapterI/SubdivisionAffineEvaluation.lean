module

public import ANNS.ChapterI.SubdivisionUniversalSimplex

/-! # Evaluating affine chains commutes with affine substitution

This is the concrete compatibility needed to identify iterates of the
ordinary singular subdivision with iterated affine subdivision.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Convexity
open scoped Simplicial Classical

namespace ANNS.SubdivisionUniversal

open SimplicialChains SmallSingular
universe u

attribute [local instance] toTopConvex

def affine {n k : ℕ} (v : Fin (k+1) → Vertex.{u} n) (x : Vertex.{u} k) : Vertex.{u} n :=
  ULift.up (x.down.iConvexComb (fun i ↦ (v i).down))

theorem affine_center {n k : ℕ} (v : Fin (k+1) → Vertex.{u} n)
    (l : ℕ) (w : Fin (l+1) → Vertex.{u} k) :
    affine v (center k l w)=center n l (affine v ∘ w) := by
  apply ULift.ext
  exact SubdivisionAffine.map_center (StdSimplex.affineMapMk (fun i ↦ (v i).down))
    l (fun j ↦ (w j).down)

theorem affine_vertices {n k : ℕ} (v : Fin (k+1) → Vertex.{u} n) :
    affine v ∘ vertices k=v := by
  funext i
  apply ULift.ext
  simp [affine,vertices]

theorem universal_affine {n k : ℕ} (v : Fin (k+1) → Vertex.{u} n) :
    pushforward (VertexTuples.map (affine v)) k (universal k)=
      generator (VertexTuples.simplicial (Vertex.{u} n)) v := by
  rw [universal,pushforward_generator,VertexTuples.map_apply,affine_vertices]

variable (X : Type u) [TopologicalSpace X]

theorem evaluation_affine {n k : ℕ} (s : (singular X) _⦋n⦌)
    (v : Fin (k+1) → Vertex.{u} n) :
    evaluation X ((evaluation X s).app (Opposite.op ⦋k⦌) v)=
      VertexTuples.map (affine v) ≫ evaluation X s := by
  ext a : 1
  apply ConcreteCategory.hom_ext
  intro w
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change s.down.hom (ULift.up ((x.down.iConvexComb (fun j ↦ (w j).down)).iConvexComb (fun i ↦ (v i).down)))=
    s.down.hom (ULift.up (x.down.iConvexComb (fun j ↦ (w j).down.iConvexComb (fun i ↦ (v i).down))))
  exact congrArg (fun z : StdSimplex ℝ (Fin (n+1)) ↦ s.down.hom (ULift.up z))
    ((StdSimplex.affineMapMk (fun i ↦ (v i).down)).isAffineMap.map_iConvexComb
      x.down (fun j ↦ (w j).down))

end ANNS.SubdivisionUniversal
