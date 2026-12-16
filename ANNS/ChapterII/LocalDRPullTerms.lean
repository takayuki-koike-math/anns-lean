module

public import ANNS.ChapterII.LocalDRFrame
public import ANNS.ChapterII.SupportPullForget

/-! # ANNS II.3.65, II.3.73. Morphisms of complexes on two spaces via pullback on open sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open OrderedCech (AbSheaf)
open OrderedCech.Comparison
open OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold
open HomologicalComplex ResolutionCycles
attribute [local instance] OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69
attribute [local instance] BaseMap.additive BaseMap.left BaseMap.right

variable {E F : Type} {X Y : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [T2Space X] [T2Space Y] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    {D : Diagram E X} {B : Diagram F Y} {f : Y ⟶ X}

structure Along (f : Y ⟶ X) (D : Diagram E X) (B : Diagram F Y) where
  onOpen : ∀ n U, (D.P n).obj U →ₗ[ℂ] (B.P n).obj (pre f U)
  res : ∀ n ⦃V U⦄ (i : V ≤ U) s,
    onOpen n V ((D.P n).restriction V U i s) =
      (B.P n).restriction _ _ (BaseMap.mono f i) (onOpen n U s)
  comm : ∀ n U s, onOpen (n+1) U ((D.d n).component U s) =
    (B.d n).component (pre f U) (onOpen n U s)

abbrev toAb (X : TopCat.{0}) := toTopSheaf (Coeff X)

abbrev abComplex (D : Diagram E X) := applied (toAb X) D.K
abbrev flat (D : Diagram E X) := (toAb X).obj D.H0
abbrev aug (D : Diagram E X) : D.flat ⟶ D.abComplex.X 0 := (toAb X).map D.ι

namespace Along
variable (φ : Along f D B)

def term (n : ℕ) : D.abComplex.X n ⟶ (push f).obj (B.abComplex.X n) where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom (φ.onOpen n U.unop).toAddMonoidHom
    naturality := fun _ _ i ↦ ConcreteCategory.hom_ext _ _ (φ.res n i.unop.le) }

theorem term_d (n : ℕ) :
    D.abComplex.d n (n+1) ≫ φ.term (n+1) = φ.term n ≫ (push f).map (B.abComplex.d n (n+1)) := by
  change (toAb X).map (D.K.d n (n+1)) ≫ _ = _ ≫ (push f).map ((toAb Y).map (B.K.d n (n+1)))
  rw [K_d,K_d]
  ext U s
  exact φ.comm n U.unop s

def chain : applied (inv f) D.abComplex ⟶ B.abComplex where
  f n := adjoint f (φ.term n)
  comm' := by
    intro i j hij
    obtain rfl : i+1 = j := hij
    exact adjoint_square f (φ.term i) (φ.term (i+1)) _ _ (φ.term_d i)

end Along

end ANNS.ChapterII.LocalDeRham.Diagram
