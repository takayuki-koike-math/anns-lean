module

public import Oka.PrincipalPartsOrder

/-! Every increasing numerical condition defines an analytic set. On each irreducible analytic subset all orders attain their common minimum on a dense analytic open. -/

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

theorem Profile.increasing (a : Profile (X := X) H) (P : (ℕ → ℕ) → Prop)
    (p : Monotone P) : AnalyticSubset X.A {x | P (H x)} :=
  a.order.increasing P p

theorem Profile.minimum (a : Profile (X := X) H)
    (h : AnalyticSubset X.A E) (r : AnalyticSets.Irreducible X.A E) :
    ∃ z ∈ E, ∀ x ∈ E, H z ≤ H x :=
  a.order.minimum h r

theorem Profile.generic (a : Profile (X := X) H)
    (h : AnalyticSubset X.A E) (r : AnalyticSets.Irreducible X.A E) :
    ∃ (b : ℕ → ℕ) (F : Set X), AnalyticSubset X.A F ∧ F ⊆ E ∧ closure (E \ F) = E ∧
      (∀ x ∈ E, b ≤ H x) ∧ ∀ x ∈ E, H x = b ↔ x ∉ F :=
  a.order.generic h r
end Oka.Grauert.AnalyticSpace.PrincipalParts
