module

public import ANNS.ChapterI.GreeneLineSmooth
public import ANNS.ChapterI.GreeneMetricContinuity

/-! # Canonical metric on dual-valued alternating forms for the unit complex line
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

def metric (p : ℕ) : HermitianMetric.ContinuousMetric (Hodge.Column n 1 p)
    (DualFormBundle.Fiber (E := Chart n) (Line M) (Fin p)) where
  form := core n p
  continuous_form := continuous_of_entries (A.formCover (Fin p)) (core n p)
    (fun j u v ↦ (smooth A j u v).continuousOn)

/-- The Hermitian metric with coefficient norm |z| and the given tangent metric. -/
def geometry : Hodge.Geometry A where
  metric := metric A
  smooth := fun _ j _ _ ↦ smooth A j _ _
  induced := by
    intro j x hx
    obtain ⟨b,hb,h⟩ := induced A j x hx
    exact ⟨b,gauge,hb,h⟩

theorem geometry_formula (p : ℕ) (x : M) (u v : Alt n p x) :
    (((geometry A).metric p).form x).inner u v =
    coefficientPair (basisAt n x).toBasis p (scalar n p x v) (scalar n p x u) := rfl


end FlatLine

end ANNS.GreeneWu
