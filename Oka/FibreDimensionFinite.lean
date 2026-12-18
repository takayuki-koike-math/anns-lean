module

public import Oka.FibreDimensionColength
public import Oka.AnalyticSpaceFiniteStalks
public import Oka.ForsterFibrePrescription

/-! A finite map injective on points identifies the direct-image stalk of the structure sheaf with the single source stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

open ComplexStalk StalkModule _root_.Oka.Grauert.Nullstellensatz

abbrev directAt (f : X ⟶ Y) (x : X) :=
  G Y.scalars (ProperImage.directStructure f) (f.base x)

def evaluation (f : X ⟶ Y) (x : X) :
    let _ := (f.stalkMap x).toAlgebra
    let _ := structureAt Y.scalars (ProperImage.directStructure f) (f.base x)
    directAt f x →ₗ[Y.LocalRing (f.base x)] X.LocalRing x := by
  let _ := (f.stalkMap x).toAlgebra
  let _ := structureAt Y.scalars (ProperImage.directStructure f) (f.base x)
  let _ := structureAt X.scalars (SheafOfModules.unit X.R) x
  exact {
    toFun t := (unitEquiv X.scalars x).symm (UnitMap.component f x t ⟨x,rfl⟩)
    map_add' t u := by rw [map_add,Pi.add_apply,map_add]
    map_smul' a t := by
      have r := FibreStalk.toFibre_act f.lift.σ Y.scalars X.scalars
        (SheafOfModules.unit X.R) (RingHom.ext f.constants) (f.base x) ⟨x,rfl⟩ a t
      have k : TraceTensor.alongHom f.lift.σ (f.base x) ⟨x,rfl⟩ = f.stalkMap x :=
        Ringed.pull_eq x f.lift
      rw [k] at r
      refine (congrArg (unitEquiv X.scalars x).symm r).trans ?_
      exact map_smul (unitEquiv X.scalars x).symm (f.stalkMap x a) _ }

theorem evaluation_bijective (e : FiniteOver f.base) (i : Function.Injective f.base) (x : X) :
    Function.Bijective (evaluation f x) := by
  refine ⟨fun t u h => UnitMap.component_injective f e i x
    ((unitEquiv X.scalars x).symm.injective h),?_⟩
  intro s
  obtain ⟨u,t⟩ := UnitMap.lift_stalk f e x s
  exact ⟨u,(congrArg (unitEquiv X.scalars x).symm t).trans
    ((unitEquiv X.scalars x).symm_apply_apply s)⟩

theorem evaluation_smul (f : X ⟶ Y) (x : X) (c : ℂ) (t : directAt f x) :
    evaluation f x (c • t) = X.scalarAt x c * evaluation f x t := by
  let _ := (f.stalkMap x).toAlgebra
  let _ := structureAt Y.scalars (ProperImage.directStructure f) (f.base x)
  rw [← StalkModule.constant_action]
  refine (map_smul (evaluation f x) (Y.scalarAt (f.base x) c) t).trans ?_
  exact congrArg (· * evaluation f x t) (at_scalar f x rfl c)

def linearEvaluation (f : X ⟶ Y) (x : X) :
    let _ := (X.scalarAt x).toAlgebra
    directAt f x →ₗ[ℂ] X.LocalRing x :=
  let _ := (X.scalarAt x).toAlgebra
  { toFun := evaluation f x
    map_add' := map_add _
    map_smul' := evaluation_smul f x }
end Oka.Grauert.AnalyticSpace.FibreDimension
