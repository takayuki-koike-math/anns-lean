module

public import Oka.PrincipalPartsValues

/-! Generic constancy of the downward closure of the set of all fibre profiles along a proper support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem lower_order : AnalyticOrder (X := Y) (lowerOn f M) := by
  refine ⟨fun c => finite_lower h m c,fun y => ?_⟩
  have t := dominates h m y
  simp only [dominated_iff] at t
  exact t

theorem lower_generic {D : Set Y} (a : AnalyticSubset Y.A D) (r : AnalyticSets.Irreducible Y.A D) :
    ∃ (B : Set (ℕ → ℕ)) (F : Set Y), AnalyticSubset Y.A F ∧ F ⊆ D ∧ closure (D \ F) = D ∧
      (∀ y ∈ D, B ⊆ lowerOn f M y) ∧ ∀ y ∈ D, lowerOn f M y = B ↔ y ∉ F :=
  (lower_order h m).generic a r
end Oka.Grauert.AnalyticSpace.PrincipalParts
