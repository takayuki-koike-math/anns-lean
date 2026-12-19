module

public import ANNS.ChapterIII.NakanoIdentity
public import ANNS.ChapterIII.LefschetzBidegrees

/-! # ANNS III.2.106. The endomorphism A and the Laplacians preserve bidegrees even at p=0 or q=0 -/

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

open NormalCoordinates

variable {v : P.MixedForm U}

theorem theta_type (hv : P.ofDegree p q v.val) :
    P.ofDegree (p+1) (q+1) ((h.Θ U).wedge v).val := by
  intro a ha
  have he := (h.theta_type ⟨a,ha⟩).apply (show TypedColumn p q (v.val ⟨a,ha⟩) from hv a ha)
  rw [Nat.add_comm 1,Nat.add_comm 1] at he
  exact he

theorem nakano_type (hv : P.ofDegree p q v.val) :
    P.ofDegree p q (nakano g h U v).val := by
  have ht := lower_type g (theta_type h hv)
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at ht
  have hw : P.ofDegree p q ((h.Θ U).wedge (lowerE g P U v)).val := by
    by_cases he : p = 0 ∨ q = 0
    · rw [lower_zero g hv he,map_zero]
      exact fun _ _ _ ↦ Submodule.zero_mem _
    have hk := theta_type h (lower_type g hv)
    rw [show p-1+1=p by omega,show q-1+1=q by omega] at hk
    exact hk
  rw [nakano_action]
  exact fun a ha i ↦ Submodule.smul_mem _ _ (Submodule.sub_mem _ (hw a ha i) (ht a ha i))

theorem box_type (hv : P.ofDegree p q v.val) :
    P.ofDegree p q (box g h U v).val := by
  have ht := antiDag_type g h (anti_type hv)
  rw [Nat.add_sub_cancel] at ht
  have hw : P.ofDegree p q (anti P U (antiDag g h U v)).val := by
    cases q with
    | zero =>
      rw [antiDag_zero g h hv,map_zero]
      exact fun _ _ _ ↦ Submodule.zero_mem _
    | succ q => exact anti_type (antiDag_type g h hv)
  rw [(formula_176 g h v).1]
  exact fun a ha i ↦ Submodule.add_mem _ (hw a ha i) (ht a ha i)

theorem boxPrime_type (hv : P.ofDegree p q v.val) :
    P.ofDegree p q (boxPrime g h U v).val := by
  have ht := holDag_type g (hol_type h hv)
  rw [Nat.add_sub_cancel] at ht
  have hw : P.ofDegree p q (hol h U (holDag g P U v)).val := by
    cases p with
    | zero =>
      rw [holDag_zero g hv,map_zero]
      exact fun _ _ _ ↦ Submodule.zero_mem _
    | succ p => exact hol_type h (holDag_type g hv)
  rw [(formula_176 g h v).2]
  exact fun a ha i ↦ Submodule.add_mem _ (hw a ha i) (ht a ha i)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
