module

public import ANNS.ChapterII.LocalDRPullTerms

/-! # ANNS II.3.65, II.3.73. Pull back the actual sheaf of closed degree-zero sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram.Along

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

variable (φ : Along f D B)


def onClosed (U : Opens X) : D.Closed U →ₗ[ℂ] B.Closed (pre f U) where
  toFun s := ⟨φ.onOpen 0 U s.val,by
    change (B.d 0).component _ _ = 0
    rw [← φ.comm,show (D.d 0).component U s.val = 0 from s.property,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def onFlat (U : Opens X) :
    Sec (Coeff X) D.H0 U →+ Sec (Coeff Y) B.H0 (pre f U) :=
  (B.sectionsEquiv (pre f U)).symm.toAddMonoidHom.comp
    ((φ.onClosed U).toAddMonoidHom.comp (D.sectionsEquiv U).toAddMonoidHom)

theorem onFlat_value (U : Opens X) (s : Sec (Coeff X) D.H0 U) :
    B.value (φ.onFlat U s) = φ.onOpen 0 U (D.value s) :=
  congrArg Subtype.val ((B.sectionsEquiv (pre f U)).apply_symm_apply (φ.onClosed U (D.sectionsEquiv U s)))

theorem onFlat_res {V U : Opens X} (i : V ≤ U) (s : Sec (Coeff X) D.H0 U) :
    φ.onFlat V (D.H0.val.map (homOfLE i).op s) =
      B.H0.val.map (homOfLE (BaseMap.mono f i)).op (φ.onFlat U s) := by
  apply B.value_injective
  rw [onFlat_value,B.value_res,onFlat_value,D.value_res,φ.res]

def coefficient : D.flat ⟶ (push f).obj B.flat where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom (φ.onFlat U.unop)
    naturality := fun _ _ i ↦ ConcreteCategory.hom_ext _ _ (φ.onFlat_res i.unop.le) }

theorem coefficient_square :
    D.aug ≫ φ.term 0 = φ.coefficient ≫ (push f).map B.aug := by
  ext U s
  exact (φ.onFlat_value U.unop s).symm

theorem chain_aug : (inv f).map D.aug ≫ φ.chain.f 0 =
    adjoint f φ.coefficient ≫ B.aug :=
  (adjoint_square f φ.coefficient (φ.term 0) D.aug B.aug φ.coefficient_square).symm

end ANNS.ChapterII.LocalDeRham.Diagram.Along
