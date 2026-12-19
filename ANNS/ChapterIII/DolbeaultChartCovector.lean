module

public import ANNS.ChapterIII.DolbeaultChartPrincipal
public import ANNS.ChapterIII.RealWeyl

/-! # ANNS III.2.120. Transport of a real principal covector to the complex chart -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

namespace LaplaceChart
open Wirtinger Paired
variable {Ω : Opens (H m)} {z : H m} {i j : Fin (m*2)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open LocalDolbeault
set_option backward.defeqAttrib.useBackward true

def realLinear (ξ : Model m) : H m →L[ℝ] ℝ :=
  (∑ i : Fin (m*2), ξ i • (ContinuousLinearMap.proj i : Model m →L[ℝ] ℝ)).comp
    (Paired.join m).symm.toContinuousLinearMap

theorem realLinear_axis (ξ : Model m) (i : Fin (m*2)) : realLinear ξ (axisR i) = ξ i := by
  simp [realLinear,axisR,Pi.single_apply]

theorem realLinear_nonzero {ξ : Model m} (hξ : ξ ≠ 0) (z : H m) :
    fderiv ℝ (realLinear ξ) z ≠ 0 := by
  rw [ContinuousLinearMap.fderiv]
  intro he
  apply hξ
  funext i
  rw [← realLinear_axis ξ i,he]
  rfl

theorem realLinear_value (ξ : Model m) (z : H m) (i : Fin (m*2)) :
    realCovector ξ i = fderiv ℝ (Complex.ofReal ∘ realLinear ξ) z (axisR i) := by
  change (ξ i : ℂ) = fderiv ℝ (Complex.ofRealCLM ∘ realLinear ξ) z (axisR i)
  rw [fderiv_comp z Complex.ofRealCLM.differentiableAt (realLinear ξ).differentiableAt,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,
    realLinear_axis]
  rfl

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
