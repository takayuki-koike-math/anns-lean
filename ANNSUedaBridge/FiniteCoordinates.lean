module

public import ANNSUedaBridge.JetQuotients
public import ANNSUedaBridge.CompletionLinear

/-! # ANNS IV.3.4. Finite coordinates transported to the formal completion -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem


variable {G : Type} [AddCommGroup G] [Module ℂ G] {W : ℕ → Type}
    [∀ n,AddCommGroup (W n)] [∀ n, Module ℂ (W n)]

/-- Finite-dimensional coordinates detected on analytic germs. -/
structure JetChart (C : Set X) (G : Type) [AddCommGroup G] [Module ℂ G]
    (W : ℕ → Type) [∀ n,AddCommGroup (W n)] [∀ n,Module ℂ (W n)] where
  analytic : G →ₗ[ℂ] (convergent C).HOne
  read : ∀ n,G →ₗ[ℂ] W n
  onto : ∀ n, Surjective ((linearRestriction C n).comp analytic)
  full : ∀ n, Surjective (read n)
  detects : ∀ n x,linearRestriction C n (analytic x) = 0 ↔ read n x = 0

namespace JetChart
variable (D : JetChart C G W)

def finite (n : ℕ) : (jets C n).HOne ≃ₗ[ℂ] W n :=
  Quotients.identify _ _ (D.onto n) (D.full n) (D.detects n)

def formal : G →ₗ[ℂ] (completed C).HOne :=
  (linearRho C).comp D.analytic

def coordinate (n : ℕ) : (completed C).HOne →ₗ[ℂ] W n :=
  (D.finite n).toLinearMap.comp (linearCoefficient C n)

theorem finite_apply (n : ℕ) (x : G) :
    D.finite n (linearRestriction C n (D.analytic x)) = D.read n x :=
  Quotients.identify_apply _ _ (D.onto n) (D.full n) (D.detects n) x

theorem coordinate_formal (n : ℕ) (x : G) :
    D.coordinate n (D.formal x) = D.read n x := by
  change D.finite n (linearCoefficient C n (linearRho C (D.analytic x))) = _
  rw [linearRho_coordinates,D.finite_apply]

theorem represent (n : ℕ) (x : (completed C).HOne) :
    ∃ y : G,∀ i ≤ n,D.coordinate i x = D.read i y := by
  obtain ⟨y,hy⟩ := D.onto n (coefficient C n x)
  have e : coefficient C n (D.formal y) = coefficient C n x :=
    (coefficient_rhoHat (D.analytic y) n).trans hy
  refine ⟨y,fun i hi => ?_⟩
  rw [← D.coordinate_formal]
  apply congrArg (D.finite i)
  change coefficient C i x = coefficient C i (D.formal y)
  rw [← transition_coefficient hi x,← transition_coefficient hi (D.formal y),e]

end JetChart
end JetSystem
end
end ANNS.ChapterIV.JetTopology
