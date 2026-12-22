module

public import ANNS.ChapterII.LocalDRVectorComparison
public import ANNS.ChapterII.LocalDRSections

/-! # ANNS III.2.116. Sections of the resolved sheaf over the constant field -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterIII.VectorResolution

open ANNS.ChapterII ANNS.ChapterII.LocalDeRham ANNS.ChapterII.FunctionRegularity ANNS.ChapterII.SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]


variable (D : Diagram E X)

attribute [local instance] ANNS.ChapterII.sections_additive


abbrev source := LocalDeRham.Vector.sheaf X D.H0

def read (U : Opens X) :
    (source D).obj.obj (op U) →ₗ[ℂ] (D.P 0).obj U :=
  ((D.w 0).onSections U).toLinearMap.comp
    (((ConstantRing.complexEquivalence X).functor.map D.ι).hom.app (op U)).hom

theorem read_eq (s : (source D).obj.obj (op U)) :
    read D U s = D.value (U := U) s := rfl

theorem read_restrict (i : V ≤ U) (s : (source D).obj.obj (op U)) :
    read D V ((source D).obj.map (homOfLE i).op s) =
      (D.P 0).restriction V U i (read D U s) := D.value_res i s

theorem read_injective (U : Opens X) : Function.Injective (read D U) :=
  D.value_injective U

theorem read_range (U : Opens X) :
    LinearMap.range (read D U) = LinearMap.ker ((D.d 0).component U) :=
  SetLike.ext fun s ↦ D.value_range s

def closedSections (U : Opens X) :
    (source D).obj.obj (op U) ≃ₗ[ℂ] LinearMap.ker ((D.d 0).component U) :=
  (LinearEquiv.ofInjective (read D U) (read_injective D U)).trans
    (LinearEquiv.ofEq _ _ (read_range D U))

theorem closedSections_apply (s : (source D).obj.obj (op U)) :
    (closedSections D U s).val = read D U s := rfl

end ANNS.ChapterIII.VectorResolution
