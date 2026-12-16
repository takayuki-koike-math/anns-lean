module

public import Oka.ConvexCartan
public import Oka.SteinCartan

/-! Cohomological characterizations of the Stein property also detect the reduction of a nilpotent thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (T : Thickening R A)

include a T

theorem thick_first :
    IsStein A ↔ ∀ M : SheafOfModules.{0} R, Coherent R M → Vanishes M 1 := by
  refine ⟨fun h _ hM => T.theoremB h hM Nat.one_pos,fun h => (first_iff a).mpr ?_⟩
  intro M hM
  exact h _ (Layers.restriction T hM)

theorem thick_cartan :
    IsStein A ↔ ∀ M : SheafOfModules.{0} R, Coherent R M →
      ∀ q : ℕ, 0 < q → Vanishes M q :=
  ⟨fun h _ hM _ hq => T.theoremB h hM hq,
    fun h => (thick_first a T).mpr (fun _ hM => h _ hM 1 Nat.one_pos)⟩

theorem thick_discrete_ideals :
    IsStein A ↔ ∀ D : Set X, IsClosed D → _root_.IsDiscrete D →
      Vanishes ((Layers.forget T).obj (A.vanishingIdeal D)) 1 := by
  exact discrete_ideals_iff a
end Oka.Grauert.Convexity
