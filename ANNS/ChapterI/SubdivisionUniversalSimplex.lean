module

public import ANNS.ChapterI.SubdivisionAffineBarycenter
public import ANNS.ChapterI.SubdivisionMeshIteration

/-! # Universal affine chains in the actual lifted standard simplex

The vertex space is lifted to the same universe as ordinary singular
chains. Evaluating an affine tuple through an arbitrary continuous
singular simplex gives an actual simplicial map, with all face maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Convexity
open scoped Simplicial BigOperators Classical

namespace ANNS.SubdivisionUniversal

open SimplicialChains SmallSingular
universe u

local instance toTopConvex (a : SimplexCategory) : ConvexSpace ℝ (SimplexCategory.toTop₀.obj a) :=
  (inferInstance : ConvexSpace ℝ (StdSimplex ℝ (Fin (a.len+1))))

abbrev Vertex (n : ℕ) := ULift.{u} (StdSimplex ℝ (Fin (n+1)))

def vertices (n : ℕ) : Fin (n+1) → Vertex.{u} n := fun i ↦ ULift.up (.single i)

def center (n k : ℕ) (v : Fin (k+1) → Vertex.{u} n) : Vertex.{u} n :=
  ULift.up (SubdivisionAffine.center (StdSimplex ℝ (Fin (n+1))) k (fun i ↦ (v i).down))

def coordinates (n : ℕ) (v : Vertex.{u} n) : Fin (n+1) → ℝ := v.down.weights

theorem center_coordinates (n k : ℕ) (v : Fin (k+1) → Vertex.{u} n) :
    coordinates n (center n k v)=SubdivisionGeometry.average k (coordinates n ∘ v) :=
  SubdivisionAffine.center_coordinates (Fin (n+1)) k (fun i ↦ (v i).down)

def face (n : ℕ) (i : Fin (n+2)) (x : Vertex.{u} n) : Vertex.{u} (n+1) :=
  ULift.up (x.down.map i.succAbove)

theorem face_center (n : ℕ) (i : Fin (n+2)) (k : ℕ) (v : Fin (k+1) → Vertex.{u} n) :
    face n i (center n k v)=center (n+1) k (face n i ∘ v) := by
  apply ULift.ext
  exact map_iConvexComb (StdSimplex.barycenter (K := ℝ) (M := Fin (k+1))) (fun j ↦ (v j).down)

theorem face_vertices (n : ℕ) (i : Fin (n+2)) : face n i ∘ vertices n=vertices (n+1) ∘ i.succAbove := by
  funext j
  apply ULift.ext
  simp [face,vertices]

def universal (n : ℕ) : VertexTuples.Chains (Vertex.{u} n) n :=
  generator (VertexTuples.simplicial (Vertex.{u} n)) (vertices n)

theorem universal_face (n : ℕ) (i : Fin (n+2)) :
    generator (VertexTuples.simplicial (Vertex.{u} (n+1))) (vertices (n+1) ∘ i.succAbove)=
      pushforward (VertexTuples.map (face n i)) n (universal n) := by
  rw [universal,pushforward_generator,VertexTuples.map_apply,face_vertices]

variable (X : Type u) [TopologicalSpace X]

def evaluation {n : ℕ} (s : (singular X) _⦋n⦌) :
    VertexTuples.simplicial (Vertex.{u} n) ⟶ singular X where
  app _ := TypeCat.ofHom (fun v ↦ ULift.up (TopCat.ofHom
    ⟨fun x ↦ s.down.hom (ULift.up (x.down.iConvexComb (fun i ↦ (v i).down))),
      s.down.hom.continuous.comp (continuous_uliftUp.comp
        ((SubdivisionAffine.continuous_combination (fun i ↦ (v i).down)).comp continuous_uliftDown))⟩))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change s.down.hom (ULift.up (x.down.iConvexComb (fun i ↦ (v (f.unop.toOrderHom i)).down)))=
      s.down.hom (ULift.up ((x.down.map f.unop.toOrderHom).iConvexComb (fun i ↦ (v i).down)))
    rw [iConvexComb_map]

theorem evaluation_apply {n k : ℕ} (s : (singular X) _⦋n⦌)
    (v : Fin (k+1) → Vertex.{u} n) (x : SimplexCategory.toTop.{u}.obj ⦋k⦌) :
    ((evaluation X s).app (Opposite.op ⦋k⦌) v).down.hom x=
      s.down.hom (ULift.up (x.down.iConvexComb (fun i ↦ (v i).down))) := rfl

theorem evaluation_vertices {n : ℕ} (s : (singular X) _⦋n⦌) :
    (evaluation X s).app (Opposite.op ⦋n⦌) (vertices n)=s := by
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rw [evaluation_apply]
  change s.down.hom (ULift.up (x.down.iConvexComb StdSimplex.single))=s.down.hom x
  rw [StdSimplex.iConvexComb_single]
  rfl

theorem evaluation_universal {n : ℕ} (s : (singular X) _⦋n⦌) :
    pushforward (evaluation X s) n (universal n)=generator (singular X) s := by
  rw [universal,pushforward_generator,evaluation_vertices]

theorem evaluation_face {n : ℕ} (s : (singular X) _⦋n+1⦌) (i : Fin (n+2)) :
    evaluation X ((singular X).δ i s)=VertexTuples.map (face n i) ≫ evaluation X s := by
  ext a : 1
  apply ConcreteCategory.hom_ext
  intro v
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change s.down.hom (ULift.up ((x.down.iConvexComb (fun j ↦ (v j).down)).map i.succAbove))=
    s.down.hom (ULift.up (x.down.iConvexComb (fun j ↦ (v j).down.map i.succAbove)))
  rw [map_iConvexComb]
  rfl

end ANNS.SubdivisionUniversal
