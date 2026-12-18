module

public import Oka.FibreCohomologyMaps
public import Oka.FlatRowStalk
public import Oka.AnalyticSpaceProjectionAdditive
public import Oka.StalkPowerBound

/-! Identity, composition and additivity of the cohomology maps on analytic fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

theorem atFibre_id (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y) :
    atFibre f (𝟙 M) q y = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (toGerm f M q y).injective
  rw [on_germs]
  unfold toPoint
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,ComplexStalk.id]
  rfl

theorem atFibre_comp (f : X ⟶ Y) (u : M ⟶ N) (v : N ⟶ L) (q : ℕ) (y : Y) :
    atFibre f (u ≫ v) q y = (atFibre f v q y).comp (atFibre f u q y) := by
  apply LinearMap.ext
  intro x
  apply (toGerm f L q y).injective
  rw [on_germs,LinearMap.comp_apply,on_germs,on_germs]
  unfold toPoint
  rw [Functor.map_comp,Functor.map_comp,ComplexStalk.comp]

theorem atFibre_add (f : X ⟶ Y) (u v : M ⟶ N) (q : ℕ) (y : Y) :
    atFibre f (u + v) q y = atFibre f u q y + atFibre f v q y := by
  apply LinearMap.ext
  intro x
  apply (toGerm f N q y).injective
  rw [on_germs,LinearMap.add_apply,map_add,on_germs,on_germs]
  unfold toPoint
  let _ := Projection.pull_additive (pullback.fst f (pointIn y))
  let _ := Projection.image_additive (pullback.snd f (pointIn y)) q
  rw [Functor.map_add,Functor.map_add,Perfect.morph_plus]

theorem atFibre_zero (f : X ⟶ Y) (q : ℕ) (y : Y) :
    atFibre f (0 : M ⟶ N) q y = 0 := by
  have t := atFibre_add f (0 : M ⟶ N) 0 q y
  rw [zero_add] at t
  exact (add_left_cancel ((add_zero _).trans t)).symm
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
