module

public import ANNS.ChapterIII.RealSymbolEstimate
public import ANNS.ChapterIII.TangentCurvature

/-! # ANNS III.2.107. The pointwise and integrated cutoff commutator for both parts of the connection -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

namespace ChernPart

variable {g h} {l : ℕ} (T : ChernPart g h p q k l)

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2300000
variable (c : Cutoff P) {ε : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem cutoff_diff (a : P.Inside ⊤) (z : a.val.domain) :
    DifferentiableAt ℝ (c.val ∘ a.val.e.symm) z.val := by
  have h := (c.smooth a).differentiableOn (by simp) z.val z.property
  have e := h.differentiableAt (a.val.domain.isOpen.mem_nhds z.property)
  exact Complex.reCLM.differentiableAt.comp z.val e

theorem comm_gradient (hc : Small g ε c.val) (u : Tests P p q) (x : X) :
    ‖atFibre g h k l x (T.comm c.smooth u)‖^2 ≤
      ε^2 / 2 * ‖atFibre g h p q x u‖^2 := by
  let a := Presentation.Metric.center P b x
  have hx : x ∈ a.val.base := Presentation.Metric.center_mem P b x
  let z : a.val.domain := ⟨_,a.val.to_domain hx⟩
  have he : (a.val.baseMetric g).m z = g.val x := by
    change baseEntries g (b.coord x) (b.coord x x) = _
    rw [baseEntries_eq,b.matrix_self]
  rw [atFibre_norm_sq,atFibre_norm_sq,point_chart g h _ _ a hx,point_chart g h _ _ a hx]
  simp only [pointPair,T.comm_values]
  exact real_symbol_estimate T.side (cutoff_diff c a z)
    ((a.val.baseMetric g).pos z z.property) (h.eval_posDef a.val z)
    (fun v ↦ by rw [he]; exact hc x v) _

theorem comm_bound_sq (hc : Small g ε c.val) (u : Tests P p q) :
    ‖embed g h k l (T.comm c.smooth u)‖^2 ≤ ε^2 / 2 * ‖embed g h p q u‖^2 := by
  obtain ⟨hi,he⟩ := embed_square g h u
  obtain ⟨hj,hd⟩ := embed_square g h (T.comm c.smooth u)
  rw [← he,← hd,← integral_const_mul]
  exact integral_mono hj (hi.const_mul _) (T.comm_gradient c hc u)

theorem comm_bound (hc : Small g ε c.val) (hε : 0 ≤ ε) (u : Tests P p q) :
    ‖embed g h k l (T.comm c.smooth u)‖ ≤ ε * ‖embed g h p q u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (T.comm_bound_sq c hc u).trans (mul_le_mul_of_nonneg_right
    (half_le_self (sq_nonneg _)) (sq_nonneg _))

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
