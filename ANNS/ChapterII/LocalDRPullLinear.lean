module

public import ANNS.ChapterII.LocalDRPullCoefficients
public import ANNS.ChapterII.LocalDRVectorComparison

/-! # ANNS II.3.65, II.3.73. Complex linearity of the kernel comparison over distinct spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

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


open SheafModules.ConstantRing (complexEquivalence)
namespace Diagram

variable (D : Diagram E X)

/-- The degree-zero comparison retains the actual complex vector space structure. -/
def closedEquiv (U : Opens X) :
    (Vector.sheaf X D.H0).obj.obj (op U) ≃ₗ[ℂ] D.Closed U where
  toAddEquiv := D.sectionsEquiv U
  map_smul' z s := by
    apply Subtype.ext
    let l := ((complexEquivalence X).functor.map D.ι).hom.app (op U)
    let a : (Vector.sheaf X D.H0).obj.obj (op U) := s
    exact (((D.w 0).onSections U).toLinearMap.comp l.hom).map_smul z a

end Diagram

namespace Diagram.Along
variable (φ : Along f D B)

def onLinear (U : Opens X) :
    (Vector.sheaf X D.H0).obj.obj (op U) →ₗ[ℂ] (Vector.sheaf Y B.H0).obj.obj (op (pre f U)) :=
  (B.closedEquiv _).symm.toLinearMap.comp
    ((φ.onClosed U).comp (D.closedEquiv U).toLinearMap)

def bundledLinear {V W : ModuleCat.{0} ℂ} (t : V →ₗ[ℂ] W) : V ⟶ W :=
  ModuleCat.ofHom t

def onLocalSystem :
    Vector.sheaf X D.H0 ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f).obj (Vector.sheaf Y B.H0) where
  hom := {
    app := fun U ↦ bundledLinear (V := (Vector.sheaf X D.H0).obj.obj U)
      (W := (Vector.sheaf Y B.H0).obj.obj (op (pre f U.unop))) (φ.onLinear U.unop)
    naturality := fun _ _ i ↦ ConcreteCategory.hom_ext _ _ (φ.onFlat_res i.unop.le) }

theorem onLocalSystem_apply (U : Opens X) (s : (Vector.sheaf X D.H0).obj.obj (op U)) :
    B.closedEquiv (pre f U) (φ.onLocalSystem.hom.app (op U) s) = φ.onClosed U (D.closedEquiv U s) :=
  (B.closedEquiv _).apply_symm_apply _

end Diagram.Along

end ANNS.ChapterII.LocalDeRham
