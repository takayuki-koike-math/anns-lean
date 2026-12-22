module

public import ANNS.ChapterIII.EnergyCauchySequence
public import ANNS.ChapterIII.LineL2Maximal

/-! # ANNS III.2.113. The lower metric sees a Cauchy sequence of minimal solutions -/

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

variable {h k l}

theorem metric_increment (e : Lighter h k) (d : Lighter k l)
    {u : L2Forms g k p (q+1)} {v : L2Forms g l p (q+1)} (he : lowerL2 g d p (q+1) v = u)
    {x : L2Forms g k p q} {y : L2Forms g l p q}
    (hx : (x,u) ∈ (dolbeault g k p q).graph) (hz : x ∈ (dolbeault g k p q).kerᗮ)
    (hy : (y,v) ∈ (dolbeault g l p q).graph) :
    dist (lowerL2 g (e.trans d) p q y) (lowerL2 g e p q x) ^ 2 ≤ ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
  have ha := (lowerL2_graph g d y v).mpr hy
  rw [he] at ha
  rw [dist_eq_norm,← lowerL2_trans g e d,← map_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_lowerL2 g e _) 2).trans ?_
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_lowerL2 g d y) 2
  rw [pythagoras hx ha hz] at hb
  exact le_sub_iff_add_le'.mpr hb

theorem closed_limit {u : L2Forms g h p (q+1)} {x : ℕ → L2Forms g h p q}
    {y : L2Forms g h p q} (hx : ∀ i,(x i,u) ∈ (dolbeault g h p q).graph)
    (ht : Tendsto x atTop (𝓝 y)) : (y,u) ∈ (dolbeault g h p q).graph := by
  have hh : IsClosed ((dolbeault g h p q).graph :
      Set (L2Forms g h p q × L2Forms g h p (q+1))) := dolbeault_closed g h p q
  exact hh.mem_of_tendsto (ht.prodMk_nhds (tendsto_const_nhds (x := u)))
    (Eventually.of_forall hx)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
