module

public import ANNS.ChapterIII.FibrePairingTests
public import ANNS.ChapterIII.DisplayPlateau
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # ANNS III.2.113. The fundamental lemma applied to scalar multiples of a fixed test form -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

variable {f : ∀ x,Fibre g h p q x} (hf : TestMeasurable g h f)
    (hi : Integrable (fun x ↦ ‖f x‖ ^ 2) (dV g))

theorem functional_ae {u : L2Forms g h p q}
    (he : ∀ v,⟪u,embed g h p q v⟫_ℂ = testFunctional g h hf hi v)
    (v : Tests P p q) :
    ∀ᵐ x ∂dV g, ⟪sectionOf g h u x,atFibre g h p q x v⟫_ℂ =
      ⟪f x,atFibre g h p q x v⟫_ℂ := by
  let := b.charted
  let := b.real ∞
  refine ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ,H n)
    (Represents.pair g h (sectionOf_rep g h u) (represents_test g h v)).1.locallyIntegrable
    (test_inner_integrable g h hf hi v).locallyIntegrable ?_
  intro c hc _
  have ht := smooth_weight P b hc
  have hz := (Represents.pair g h (sectionOf_rep g h u)
    (represents_test g h (scalarTest ht p q v))).2.trans (he _)
  change _ = ∫ x, ⟪f x,atFibre g h p q x (scalarTest ht p q v)⟫_ℂ ∂dV g at hz
  simpa only [scalarTest_point,inner_smul_right,Complex.real_smul] using hz

include hf hi in
theorem exists_test_match :
    ∃ u : L2Forms g h p q,∀ v : Tests P p q,∀ᵐ x ∂dV g,
      ⟪sectionOf g h u x,atFibre g h p q x v⟫_ℂ = ⟪f x,atFibre g h p q x v⟫_ℂ := by
  obtain ⟨u,_,hu⟩ := riesz_dense (D := Tests P p q) (E := L2Forms g h p q)
    (embed g h p q) (embed_dense g h p q) (testFunctional g h hf hi)
    (integral_nonneg (μ := dV g) fun x ↦ sq_nonneg ‖f x‖) (testFunctional_bound g h hf hi)
  exact ⟨u,functional_ae g h hf hi hu⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
