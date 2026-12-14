import ANNS.ChapterI.SubdivisionUniversalSimplex

/-! Actual subdivision chains, chain homotopy, and quantitative mesh. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

universe u

example (n : ℕ) :
    Homotopy
      (𝟙 (ANNS.SimplicialCochains.integerComplex
        (ANNS.VertexTuples.simplicial (ANNS.SubdivisionUniversal.Vertex.{u} n))))
      (ANNS.VertexTuples.subdivisionMap (ANNS.SubdivisionUniversal.Vertex.{u} n)
        (ANNS.SubdivisionUniversal.center n)) :=
  ANNS.VertexTuples.subdivisionHomotopy _ _

example (n k N : ℕ) (D : ℝ)
    (x : ANNS.VertexTuples.Chains (ANNS.SubdivisionUniversal.Vertex.{u} n) k)
    (hx : x ∈ ANNS.SubdivisionGeometry.meshSupport (ANNS.SubdivisionUniversal.coordinates n) k D) :
    ((ANNS.VertexTuples.subdivision _ (ANNS.SubdivisionUniversal.center n) k)^N) x ∈
      ANNS.SubdivisionGeometry.meshSupport (ANNS.SubdivisionUniversal.coordinates n) k
        ((ANNS.SubdivisionGeometry.ratio k)^N*D) :=
  ANNS.SubdivisionGeometry.subdivision_pow_mesh _ _
    (ANNS.SubdivisionUniversal.center_coordinates n) k N D hx

example (X : Type u) [TopologicalSpace X] (n : ℕ)
    (s : (ANNS.SmallSingular.singular X) _⦋n⦌) :
    ANNS.SimplicialChains.pushforward (ANNS.SubdivisionUniversal.evaluation X s) n
        (ANNS.SubdivisionUniversal.universal n)=
      ANNS.SimplicialChains.generator (ANNS.SmallSingular.singular X) s :=
  ANNS.SubdivisionUniversal.evaluation_universal X s
