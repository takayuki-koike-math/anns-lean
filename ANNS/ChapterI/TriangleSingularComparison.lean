module

public import ANNS.ChapterI.TriangleCharacteristicMaps

/-! # The canonical simplicial-to-singular chain map for I.7.19

The finite chain complex is tied to its geometric realization: its basis
vertices and edges map to the actual characteristic singular simplices, and
the boundary identity is verified. No singular/simplicial comparison theorem
is assumed and no singular-homology isomorphism is claimed here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits

namespace ANNS.TriangleBoundary

abbrev singularComplex : ChainComplex (ModuleCat ℤ) ℕ :=
  (TopCat.toSSet.obj (TopCat.of geometricBoundary)).chainComplex (ModuleCat.of ℤ ℤ)

def vertexSingularChain (i : Fin 3) : singularComplex.X 0 :=
  AlgebraicTopology.pointChain (ModuleCat.of ℤ ℤ) (boundaryVertex i) 1

def edgeSingularChain (i : Fin 3) : singularComplex.X 1 :=
  AlgebraicTopology.pathChain (ModuleCat.of ℤ ℤ) (edgePath i) 1

def vertexChainMap : ModuleCat.of ℤ Chains ⟶ singularComplex.X 0 :=
  ModuleCat.ofHom ((Pi.basisFun ℤ (Fin 3)).constr ℕ vertexSingularChain)

def edgeChainMap : ModuleCat.of ℤ Chains ⟶ singularComplex.X 1 :=
  ModuleCat.ofHom ((Pi.basisFun ℤ (Fin 3)).constr ℕ edgeSingularChain)

theorem vertexChainMap_basis (i : Fin 3) :
    vertexChainMap (Pi.single i 1) =
      AlgebraicTopology.pointChain (ModuleCat.of ℤ ℤ) (boundaryVertex i) 1 := by
  change (Pi.basisFun ℤ (Fin 3)).constr ℕ vertexSingularChain _ = vertexSingularChain i
  convert (Pi.basisFun ℤ (Fin 3)).constr_basis ℕ vertexSingularChain i using 1
  simp only [Pi.basisFun_apply]

theorem edgeChainMap_basis (i : Fin 3) :
    edgeChainMap (Pi.single i 1) =
      AlgebraicTopology.pathChain (ModuleCat.of ℤ ℤ) (edgePath i) 1 := by
  change (Pi.basisFun ℤ (Fin 3)).constr ℕ edgeSingularChain _ = edgeSingularChain i
  convert (Pi.basisFun ℤ (Fin 3)).constr_basis ℕ edgeSingularChain i using 1
  simp only [Pi.basisFun_apply]

theorem comparison_boundary :
    edgeChainMap ≫ singularComplex.d 1 0 = ModuleCat.ofHom boundary ≫ vertexChainMap := by
  apply ModuleCat.hom_ext
  apply (Pi.basisFun ℤ (Fin 3)).ext
  intro i
  change singularComplex.d 1 0 (edgeChainMap ((Pi.basisFun ℤ (Fin 3)) i)) =
    vertexChainMap (boundary ((Pi.basisFun ℤ (Fin 3)) i))
  rw [Pi.basisFun_apply,edgeChainMap_basis,boundary_basis,map_sub,
    vertexChainMap_basis,vertexChainMap_basis]
  exact congr($(edgePath_boundary i) (1 : ℤ))

def comparisonComponent : ∀ q, chainComplex.X q ⟶ singularComplex.X q
  | 0 => vertexChainMap
  | 1 => edgeChainMap
  | _+2 => 0

/-- The canonical chain map from the displayed simplicial complex to actual singular chains. -/
def singularComparison : chainComplex ⟶ singularComplex :=
  ChainComplex.ofHom comparisonComponent (by
    intro q
    cases q with
    | zero =>
      change edgeChainMap ≫ singularComplex.d 1 0 = chainComplex.d 1 0 ≫ vertexChainMap
      rw [chainComplex_boundary]
      exact comparison_boundary
    | succ q =>
      cases q <;> simp [comparisonComponent,chainComplex,ChainComplex.of.d,differential])

end ANNS.TriangleBoundary
