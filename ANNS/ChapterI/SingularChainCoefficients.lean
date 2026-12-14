module

public import ANNS.ChapterI.SingularPaths

/-! # Coefficients of individual singular simplices

The maps below operate on mathlib's actual coproduct-based chain complex.
They detect that a simplex outside the image of a map cannot occur in a
chain pushed forward along that map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits
open scoped Simplicial Classical
universe u v w

namespace ANNS.AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
variable (R : C) {X Y : SSet.{w}} {n : ℕ}

/-- Projection onto one simplex's coefficient in the actual chain object. -/
def simplexCoefficient (σ : X _⦋n⦌) : (X.chainComplex R).X n ⟶ R := by
  classical
  exact Sigma.desc (fun τ ↦ if τ = σ then 𝟙 R else 0)

@[reassoc (attr := simp)]
theorem ι_simplexCoefficient (σ τ : X _⦋n⦌) :
    X.ιChainComplex τ ≫ simplexCoefficient R σ = if τ = σ then 𝟙 R else 0 := by
  classical
  simp [simplexCoefficient, SSet.ιChainComplex]

/-- Pushforward chains have zero coefficient at every simplex outside the image. -/
theorem chainMap_coefficient_eq_zero (f : X ⟶ Y) (σ : Y _⦋n⦌)
    (hσ : ∀ τ : X _⦋n⦌, f.app _ τ ≠ σ) :
    (SSet.chainComplexMap f R).f n ≫ simplexCoefficient R σ = 0 := by
  apply SSet.chainComplex_hom_ext
  intro τ
  simp [hσ τ]

end ANNS.AlgebraicTopology
