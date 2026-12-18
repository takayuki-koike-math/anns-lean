module

public import Oka.RelativeFlatnessFiniteModule

/-! A finite pushforward is flat over a third space exactly when all its summands are flat there. -/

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

theorem finite_flat (f : X ⟶ Y) (g : Y ⟶ Z) (M : SheafOfModules.{0} X.R) (h : FiniteOver f.base)
    (y : Y) :
    FlatOver g.lift (push f.lift.σ M) Y.scalars y ↔
      ∀ w : Fiber f.base y, FlatOver (f ≫ g).lift M X.scalars w.val := by
  let A := Z.LocalRing (g.base y)
  let F := fun w : Fiber f.base y => G X.scalars M w.val
  let D := G Y.scalars (push f.lift.σ M) y
  let _ : ∀ w : Fiber f.base y, Module A (F w) := overModule f g M y
  let _ : Module A D := Module.compHom _ (g.stalkMap y)
  let e := FibreStalk.equivalence f.lift.σ Y.scalars X.scalars M (RingHom.ext f.constants) h y
  have t (r : A) (v : D) : e.toAddEquiv (r • v) = (RingEquiv.refl A) r • e.toAddEquiv v := by
    funext w
    exact FibreStalk.toFibre_act f.lift.σ Y.scalars X.scalars M
      (RingHom.ext f.constants) y w (g.stalkMap y r) v
  have b := LocalBase.flat_congr (M := D) (N := ∀ w, F w) (RingEquiv.refl A) e.toAddEquiv t
  let _ := (h.finite y).fintype
  exact b.trans (flat_pi.trans (forall_congr' fun w => component_iff f g M y w))

theorem finite_nonflat (f : X ⟶ Y) (g : Y ⟶ Z) (M : SheafOfModules.{0} X.R)
    (h : FiniteOver f.base) :
    nonflat g (push f.lift.σ M) = f.base '' nonflat (f ≫ g) M := by
  ext y
  rw [nonflat,Set.mem_ofPred_eq,finite_flat f g M h,not_forall]
  exact ⟨fun ⟨w,u⟩ => ⟨w.val,u,w.property⟩,fun ⟨x,b,a⟩ => ⟨⟨x,a⟩,b⟩⟩
end Oka.Grauert.AnalyticSpace.RelativeFlatness
