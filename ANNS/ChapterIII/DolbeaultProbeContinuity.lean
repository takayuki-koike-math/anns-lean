module

public import ANNS.ChapterIII.DolbeaultProbeFrame

/-! # ANNS III.2.120. The continuous test map into the Frechet space of global forms -/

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

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)

namespace DisplayProbe.LaplaceChart
open LocalDolbeault TensorProduct ANNS.EllipticLocal
variable {p q} (a : P.Inside ⊤) (l : Slot a.val.dim r p q) (φ : Bidegree.Test a.val.domain)
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

def probe : Bidegree.Test a.val.domain →L[ℂ] D.Global p q where
  toLinearMap := (D.readForm p q).symm.toLinearMap.comp (probeLM a l)
  cont := by
    apply (TestFunction.continuous_iff_continuous_comp _).mpr
    intro L hL
    let := ANNS.SmoothVectorSupported.completeSpace (F := ℂ) L
    let := ANNS.SmoothVectorSupported.firstCountable (F := ℂ) L
    let F := (D.readForm p q).symm.toLinearMap.comp (probeLM a l)
    let E := (TestFunction.ofSupportedInCLM ℂ hL (F := ℂ) (n := ⊤)).toLinearMap
    refine D.continuous_of_points p q (F.comp E) ?_
    intro c y hy i d
    refine Continuous.congr ((show Continuous
      (fun f : ANNS.SmoothVectorSupported.Space (F := ℂ) L ↦ f (a.val.e y))
      from continuous_eval_const (a.val.e y)).smul
      (continuous_const (y := d (frameValue a l c y i)))) ?_
    intro f
    let ψ := TestFunction.ofSupportedIn hL f
    change ψ (a.val.e y) • d (frameValue a l c y i) =
      d (Form.point (D.readForm p q ((D.readForm p q).symm (piece a l ψ))) c y i)
    rw [LinearEquiv.apply_symm_apply,piece_point a l _ c hy,map_smul]

omit [CompactSpace X] in
theorem read_probe (c : P.Display) (hx : x ∈ c.base) (i : Fin r) :
    Form.point (D.readForm p q (probe D a l φ)) c x i = φ (a.val.e x) • frameValue a l c x i := by
  change Form.point (D.readForm p q ((D.readForm p q).symm (piece a l φ))) c x i = _
  rw [LinearEquiv.apply_symm_apply,piece_point a l φ c hx]

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
