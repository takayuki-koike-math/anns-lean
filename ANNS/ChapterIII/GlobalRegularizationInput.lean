module

public import ANNS.ChapterIII.RegularizingFamily
public import ANNS.ChapterIII.SmoothCurrentComparison
public import ANNS.ChapterIII.CompletePshMetric

/-! # ANNS III.2.113. The precise global regularization input and its proof for smooth metrics -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {s t : P.SingularMetric} {ε : X → ℝ}
    {a : ℕ → P.Metric} {δ : ℕ → X → ℝ}

/-- The sole analytic citation used in III.2.113, [De1, Thm. 9.1, pp. 504–505],
restricted to these data. No solvability or L² estimate is included. -/
def RegularizationInput (s : P.SingularMetric) (ε : X → ℝ) : Prop :=
  g.Kahler → (∃ φ,Fundamental.Metric.PshExhaustion A φ) →
    Continuous ε → (∀ x,0 < ε x) → SingularLower g s ε →
    ∃ a δ,Regularizes g s ε a δ

omit [T2Space X] in
theorem Regularizes.congr (ha : Regularizes g s ε a δ) (he : s.Equivalent t) :
    Regularizes g t ε a δ :=
  ⟨ha.increases.congr g he,ha.loss,ha.lower⟩

omit [T2Space X] in
theorem regularizes_constant (hs : SmoothCurvatureLower g h ε) :
    Regularizes g (SingularMetric.ofSmooth h) ε (fun _ ↦ h) (fun _ _ ↦ 0) := by
  refine ⟨⟨fun _ _ _ ↦ Lighter.refl h,?_⟩,?_,?_⟩
  · exact ae_of_all _ fun x ↦ by
      rw [bundleWeight_smooth]
      exact tendsto_const_nhds
  · exact ⟨fun _ ↦ continuous_const,fun _ _ ↦ le_rfl,
      ⟨fun _ ↦ 0,continuous_const,fun _ _ ↦ le_rfl⟩,ae_of_all _ fun _ ↦ tendsto_const_nhds⟩
  intro i
  convert hs using 1
  funext x
  simp

omit [T2Space X] in
theorem regularization_if_smooth (he : s.Equivalent (SingularMetric.ofSmooth h)) :
    RegularizationInput g s ε := by
  intro _ _ hc hp hl
  have hs := SingularLower.smooth g h hc (fun x ↦ (hp x).le) (hl.congr g he)
  exact ⟨_,_,(regularizes_constant g h hs).congr g (fun a ↦ (he a).symm)⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
