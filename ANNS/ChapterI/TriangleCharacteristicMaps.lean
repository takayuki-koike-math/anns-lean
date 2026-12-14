module

public import ANNS.ChapterI.TriangleEdges
public import ANNS.ChapterI.TriangleBoundaryComplex

/-! # The ordered standard-simplex characteristic maps in I.7.19

The affine chart is exactly (s,t) -> s v_i + t v_(i+1). Its endpoint
restrictions are the indicated vertices. As an actual singular chain its
boundary is v_(i+1)-v_i, matching the integer incidence matrix.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Geometry Topology Convexity CategoryTheory

namespace ANNS.TriangleBoundary

theorem edgeChart_apply (i : Fin 3) (t : unitInterval) :
    (edgeChart i t).val = edgePoint i t.val := rfl

def simplexEdgeChart (i : Fin 3) :
    StdSimplex ℝ (Fin 2) ≃ₜ convexHull ℝ ({vertex i,vertex (i+1)} : Set Ambient) :=
  StdSimplex.homeomorphI.trans (edgeChart i)

theorem simplexEdgeChart_affine (i : Fin 3) (s : StdSimplex ℝ (Fin 2)) :
    (simplexEdgeChart i s).val = s.weights 0 • vertex i + s.weights 1 • vertex (i+1) := by
  change (edgeChart i (StdSimplex.homeomorphI s)).val = _
  rw [edgeChart_apply,StdSimplex.homeomorphI_apply_coe]
  have hs : s.weights 0+s.weights 1=1 := s.total_fin_two
  unfold edgePoint
  rw [show 1-s.weights 1=s.weights 0 by linarith]

theorem simplexEdgeChart_first (i : Fin 3) :
    (simplexEdgeChart i (.single 0)).val = vertex i := by
  simp [simplexEdgeChart,edgeChart_apply]

theorem simplexEdgeChart_last (i : Fin 3) :
    (simplexEdgeChart i (.single 1)).val = vertex (i+1) := by
  simp [simplexEdgeChart,edgeChart_apply]

def boundaryVertex (i : Fin 3) : geometricBoundary :=
  ⟨vertex i, by simpa using edgePoint_mem_boundary i (t := 0) (by constructor <;> norm_num)⟩

def edgePath (i : Fin 3) : Path (boundaryVertex i) (boundaryVertex (i+1)) where
  toFun t := ⟨edgePoint i t.val,edgePoint_mem_boundary i t.property⟩
  continuous_toFun := ((continuous_edgePoint i).comp continuous_subtypeVal).subtype_mk _
  source' := Subtype.ext (edgePoint_zero i)
  target' := Subtype.ext (edgePoint_one i)

/-- The face signs in the geometric model agree with the computed integer boundary. -/
theorem edgePath_boundary (i : Fin 3) :
    AlgebraicTopology.pathChain (ModuleCat.of ℤ ℤ) (edgePath i) ≫
      ((TopCat.toSSet.obj (TopCat.of geometricBoundary)).chainComplex (ModuleCat.of ℤ ℤ)).d 1 0 =
    AlgebraicTopology.pointChain (ModuleCat.of ℤ ℤ) (boundaryVertex (i+1)) -
      AlgebraicTopology.pointChain (ModuleCat.of ℤ ℤ) (boundaryVertex i) :=
  AlgebraicTopology.pathChain_boundary _ _

theorem edgeFaces_bijective : Bijective
    (fun i : Fin 3 ↦ (⟨{i,i+1},by fin_cases i <;> decide⟩ : {s : Finset (Fin 3) // s.card=2})) := by
  decide

/-- The three oriented edges index all two-vertex faces exactly once. -/
def edgeFacesEquiv : Fin 3 ≃ {s : Finset (Fin 3) // s.card=2} :=
  Equiv.ofBijective _ edgeFaces_bijective

end ANNS.TriangleBoundary
