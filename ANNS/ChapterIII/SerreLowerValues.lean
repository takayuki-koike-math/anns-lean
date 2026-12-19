module

public import ANNS.ChapterIII.SerreFrameExpansion

/-! # ANNS III.2.121. Metric dual coordinates of forms and their transformation law -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
variable (h : P.Metric)
variable (u : P.Form U p q)

def lower (a : P.Display) (x : X) (i : Fin r) : Bidegree.Alg a.dim :=
  ∑ j, h.form x (a.basisVector x i) (a.basisVector x j) • barAlg _ (Form.point u a x j)

theorem lower_degree (a : P.Display) (ha : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
    ofType q p (lower h u a x i) := by
  rw [ofType,lower,TensorProduct.tmul_sum]
  exact Submodule.sum_mem _ fun j _ ↦
    type_smul _ (conjugate_type (Form.point_degree u a ha hu j))

theorem lower_change (a d : P.Display) (ha : x ∈ a.base) (hd : x ∈ d.base) (hu : x ∈ U)
    (i : Fin r) :
    lower h u a x i = ∑ j, d.coefficient a j i x •
      Bidegree.back (Jacobian.hol (a.coords d) (a.e x)) (lower h u d x j) := by
  simp only [lower,Form.point_change u a d ha hd hu,map_sum,map_smul,barAlg_smul,
    Finset.smul_sum,smul_smul,back_bar]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_smul,← Finset.sum_smul,metric_right h a d ha,metric_left h d a hd]

def dualValues : Q.Values := fun c ↦ lower h u (B.flip.display c)

theorem dualValues_change (c d : Q.Display) (hc : x ∈ c.base) (hd : x ∈ d.base) (hu : x ∈ U)
    (i : Fin r) :
    B.dualValues h u c x i = ∑ j, c.coefficient d i j x •
      Bidegree.back (Jacobian.hol (c.coords d) (c.e x)) (B.dualValues h u d x j) := by
  have e := lower_change h u (B.flip.display c) (B.flip.display d) hc hd hu i
  simp only [B.flip.dual_change d c hd hc] at e
  exact e

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
