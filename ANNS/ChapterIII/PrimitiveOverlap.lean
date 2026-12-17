module

public import ANNS.ChapterIII.LinePrimitive
public import ANNS.ChapterIII.LogarithmEntries

/-! # ANNS III.2.22. The local primitive equations with the signs of Remark A.1.5 -/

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

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

variable {f : X → ℂ}

theorem beta_change (ha : U ≤ a.base) (hb : U ≤ b.base)
    (hf : L.GoodOn U f)
    (he : ∀ x ∈ U, a.coefficient b 0 0 x = Complex.exp (period * f x)) :
    L.realRes 1 ha (h.beta a) - L.realRes 1 hb (h.beta b) =
      L.realD U 0 hf.real.zeroForm := by
  apply Subtype.ext
  funext c
  let p := ((h.weight_smooth a).smaller ha).complex
  let q := ((h.weight_smooth b).smaller hb).complex
  have t : ∀ z ∈ c.val.domain, (p.read c).val z - (q.read c).val z =
      (Real.log (‖Complex.exp (period * (hf.smooth.read c).val z)‖ ^ 2) : ℂ) := by
    intro z hz
    have hx := c.property (c.val.from_domain hz)
    rw [p.read_eq _ hz,q.read_eq _ hz,hf.smooth.read_eq _ hz,← he _ hx,
      h.weight_change a b (ha hx) (hb hx),Complex.ofReal_sub,sub_sub_cancel]
  change dc (direction c.val.domain) (scalar _ (p.read c)) -
    dc (direction c.val.domain) (scalar _ (q.read c)) =
      d (direction c.val.domain) (scalar _ (hf.real.complex.read c))
  rw [hf.real_read]
  exact dc_logarithm (hf.analytic_read c) t

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
