module

public import Oka.RelativeFlatnessCut

/-! The recursive flatness criterion at a point of an analytic family with regular fibre. -/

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

variable (m : Coherent X.R M)
include m

theorem order_last (a : RegularAt f n x) :
    orderAt f M n x ↔ x ∉ nonfree M := by
  let _ := sliceLocal f x
  let _ := (f.stalkMap x).toAlgebra
  let _ : IsLocalHom (algebraMap (Y.LocalRing (f.base x)) (X.LocalRing x)) := f.local x
  let _ : Module.Flat (Y.LocalRing (f.base x)) (X.LocalRing x) := a.1
  let _ := StalkModule.finite X.scalars M x m.1
  rw [nonfree_iff m,not_not]
  exact a.closed.last

theorem order_step (H : IsStein X.A) (a : RegularAt f n x) (h : k ≤ n)
    (s : I → Sec M ⊤) (u : Function.Surjective (linearStalk (Presentation.project s) x)) :
    orderAt f M k x ↔ orderAt f (relationsOf s) (k+1) x ∧
      x ∉ onSet f (nonfree M) (n-k) := by
  let _ := sliceLocal f x
  let _ := (f.stalkMap x).toAlgebra
  let _ : IsLocalHom (algebraMap (Y.LocalRing (f.base x)) (X.LocalRing x)) := f.local x
  let _ : Module.Flat (Y.LocalRing (f.base x)) (X.LocalRing x) := a.1
  let _ := StalkModule.finite X.scalars M x m.1
  let _ := tuple_free X I x
  obtain ⟨b,e⟩ := stalk_sequence s x
  rw [obstacle_iff H m,not_le]
  exact a.closed.step b e u h
end Oka.Grauert.AnalyticSpace.RelativeFlatness
