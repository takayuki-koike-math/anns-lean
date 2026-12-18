module

public import Oka.AnalyticSpaceUnitMono
public import Oka.FibreStalkAction

/-! A proper map with finite fibres induces finite homomorphisms on local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence ComplexStalk StalkModule
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]

open _root_.Oka.Grauert.Nullstellensatz

theorem finite_stalks (f : X ⟶ Y) (h : IsProperMap f.base)
    (e : FiniteOver f.base) (x : X) : (f.stalkMap x).Finite := by
  let _ := (f.stalkMap x).toAlgebra
  let N := ProperImage.directStructure f
  let _ := structureAt Y.scalars N (f.base x)
  let _ := structureAt X.scalars (SheafOfModules.unit X.R) x
  let _ := StalkModule.finite Y.scalars N (f.base x) (ProperImage.coherent f h).1
  let q : G Y.scalars N (f.base x) →ₗ[Y.LocalRing (f.base x)] X.LocalRing x := {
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
  apply Module.Finite.of_surjective q
  intro s
  obtain ⟨u,t⟩ := UnitMap.lift_stalk f e x s
  exact ⟨u,(congrArg (unitEquiv X.scalars x).symm t).trans
    ((unitEquiv X.scalars x).symm_apply_apply s)⟩
end Oka.Grauert.AnalyticSpace
