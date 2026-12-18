module

public import Oka.RelativeFlatnessCoordinates
public import Oka.AnalyticSpaceSplitStein
public import Oka.AnalyticSpaceUnitMono
public import Oka.FibreStalkAction

/-! The action of the final base on each summand of a finite direct image stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {g : Y ⟶ Z}

theorem flat_pi {A : Type} [CommRing A] {F : I → Type}
    [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)] :
    Module.Flat A (∀ i, F i) ↔ ∀ i, Module.Flat A (F i) :=
  (Module.Flat.equiv_iff (DirectSum.linearEquivFunOnFintype A I F).symm).trans
    Module.Flat.directSum_iff

abbrev overModule (f : X ⟶ Y) (g : Y ⟶ Z) (M : SheafOfModules.{0} X.R) (y : Y)
    (w : Fiber f.base y) :
    Module (Z.LocalRing (g.base y)) (G X.scalars M w.val) :=
  Module.compHom (G X.scalars M w.val)
    ((TraceTensor.alongHom f.lift.σ y w).comp (g.stalkMap y))

theorem component_iff (f : X ⟶ Y) (g : Y ⟶ Z) (M : SheafOfModules.{0} X.R) (y : Y)
    (w : Fiber f.base y) :
    let _ := overModule f g M y w
    Module.Flat (Z.LocalRing (g.base y)) (G X.scalars M w.val) ↔
      FlatOver (f ≫ g).lift M X.scalars w.val := by
  rcases w with ⟨x,h⟩
  change f.base x = y at h
  subst y
  have e : (TraceTensor.alongHom f.lift.σ (f.base x) ⟨x,rfl⟩).comp (g.stalkMap (f.base x)) =
      (f ≫ g).stalkMap x := RingHom.ext fun a => (comp_stalk f g x a).symm
  dsimp only [overModule]
  rw [e]
  rfl
end Oka.Grauert.AnalyticSpace.RelativeFlatness
