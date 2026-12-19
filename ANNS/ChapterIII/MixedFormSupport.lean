module

public import ANNS.ChapterIII.HodgeStokes
public import ANNS.ChapterIII.MixedChernDifferentials

/-! # ANNS III.2.105. Support of mixed forms and the pointwise and differential operators -/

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


def Supported (v : P.MixedForm U) (K : Set X) : Prop :=
  ∀ (a : P.Inside U) (z : a.val.domain), a.val.e.symm z ∉ K → values v a z = 0

def Compact (v : P.MixedForm U) : Prop := ∃ K, IsCompact K ∧ Supported v K

variable {v w : P.MixedForm U}

theorem Supported.symbol (hv : Supported v K) (F : Natural) :
    Supported (Presentation.symbol g F P U v) K := by
  intro a z hz
  rw [symbol_values,hv a z hz]
  exact funext fun _ ↦ map_zero _

theorem Supported.pair (h : P.Metric) (hv : Supported v K ∨ Supported w K) :
    Carried (h.pair v w) K := by
  intro a z hz he
  rw [h.pair_formula,map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [wedge_eval,wedge_eval,
    show Bidegree.evaluate a.val.domain z (cbar a.val.domain (w.val a i)) =
      barAlg a.val.dim (values w a ⟨z,hz⟩ i) from evaluate_bar z _]
  rcases hv with ht|ht
  · rw [show Bidegree.evaluate a.val.domain z (v.val a j) = 0 from
         congrFun (ht a ⟨z,hz⟩ he) j,mul_zero,zero_mul]
  · rw [ht a ⟨z,hz⟩ he,Pi.zero_apply,map_zero,mul_zero]

theorem Supported.deriv (hv : Supported v K) (hk : IsClosed K)
    (a : P.Inside U) (z : a.val.domain) (hz : a.val.e.symm z ∉ K) (i : Fin r) (s : Side) :
    Bidegree.evaluate a.val.domain z (onForms a.val.domain s (v.val a i)) = 0 := by
  apply derived_zero z.property
  have h := (a.val.e.continuousAt_symm z.property.1).eventually
    (hk.isOpen_compl.eventually_mem hz)
  filter_upwards [a.val.domain.isOpen.mem_nhds z.property,h] with y hy he
  exact congrFun (hv a ⟨y,hy⟩ he) i

theorem Supported.anti (hv : Supported v K) (hk : IsClosed K) :
    Supported (Hodge.anti P U v) K :=
  fun a z hz ↦ funext fun i ↦ hv.deriv hk a z hz i .anti

theorem Supported.hol (h : P.Metric) (hv : Supported v K) (hk : IsClosed K) :
    Supported (Hodge.hol h U v) K := by
  intro a z hz
  funext i
  change Bidegree.evaluate a.val.domain z ((holOp (h.Γ a.val) (v.val a)) i) = 0
  rw [holOp_apply,Pi.add_apply,component_apply,map_add,hv.deriv hk a z hz i .hol,zero_add]
  change Bidegree.evaluate a.val.domain z (∑ j, h.Γ a.val i j * v.val a j) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [wedge_eval,show Bidegree.evaluate a.val.domain z (v.val a j) = 0 from
      congrFun (hv a z hz) j,mul_zero]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
