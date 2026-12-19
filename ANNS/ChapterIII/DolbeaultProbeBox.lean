module

public import ANNS.ChapterIII.DolbeaultProbeCoordinates

/-! # ANNS III.2.120. Identifying the second order expression with (176) -/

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

omit [CompactSpace X]
omit [T2Space X]
def onGlobal (p q : ℕ) : Module.End ℂ (D.Global p q) :=
  (D.readForm p q).symm.toLinearMap.comp ((laplace g h ⊤ p q).comp (D.readForm p q).toLinearMap)

theorem onGlobal_mixed (v : D.Global p q) :
    mixed D p q (onGlobal g h D p q v) = box g h ⊤ (mixed D p q v) := by
  simp only [onGlobal,mixed,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

theorem onGlobal_column (v : D.Global p q) :
    columnAt D a (onGlobal g h D p q v) =
      (daggerFirst (a.val.baseMetric g) (h.Γ a.val)).sq (antiFirst a.val.domain r)
        (columnAt D a v) := by
  change (mixed D p q (onGlobal g h D p q v)).val a = _
  rw [onGlobal_mixed,(formula_176 g h _).1,First.sq,add_comm]
  rfl

theorem onGlobal_supported {v : D.Global p q} (hk : IsClosed K)
    (hv : Supported (mixed D p q v) K) :
    Supported (mixed D p q (onGlobal g h D p q v)) K := by
  rw [onGlobal_mixed,(formula_176 g h _).1]
  intro c z hz
  rw [values_add,(Supported.antiDag g h hv hk).anti hk c z hz,
    Supported.antiDag g h (hv.anti hk) hk c z hz,zero_add]

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
