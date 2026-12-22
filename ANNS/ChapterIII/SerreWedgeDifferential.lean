module

public import ANNS.ChapterIII.SerreWedgeSymmetry
public import ANNS.ChapterIII.MixedFormSupport

/-! # ANNS III.2.121. The Leibniz rule and compact support of the evaluation product -/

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

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
variable {k l : ℕ} {K : Set X}

variable (w : Q.Form U k l) (v : P.Form U p q)

theorem wedge_dbar (a : P.Inside U) :
    (part .anti (B.wedge w v)).val a =
      (B.wedge (Q.dbar U k l w) v).val a +
        ((-1:ℂ)^(k+l)) • (B.wedge w (P.dbar U p q v)).val a := by
  change onForms a.val.domain .anti (B.localWedge w v a) =
    B.localWedge _ _ a + ((-1:ℂ)^(k+l)) • B.localWedge _ _ a
  simp only [localWedge,map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    partial_wedge .anti (w.property.2 _ (B.inside a).property i) (v.val a i)

theorem density_dbar (x : X) (hu : x ∈ U) :
    Hodge.value g (part .anti (B.wedge w v)) x =
      Hodge.value g (B.wedge (Q.dbar U k l w) v) x +
      (-1:ℂ)^(k+l) * Hodge.value g (B.wedge w (P.dbar U p q v)) x := by
  obtain ⟨a,hx⟩ := Hodge.inside P hu
  simp only [Hodge.value_eq g _ a hx,localDensity,quotient,B.wedge_dbar,map_add,map_smul,
    smul_eq_mul,add_div,mul_div_assoc]

theorem carried (hs : Supported (Q.asMixed U k l w) K ∨ Supported (P.asMixed U p q v) K) :
    Carried (B.wedge w v) K := by
  intro a z hz he
  change Bidegree.evaluate _ z (B.localWedge w v a) = 0
  rw [localWedge,map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [wedge_eval]
  rcases hs with hs|hs
  · exact mul_eq_zero_of_left (congrFun (hs (B.inside a) ⟨z,hz⟩ he) i) _
  · exact mul_eq_zero_of_right _ (congrFun (hs a ⟨z,hz⟩ he) i)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
