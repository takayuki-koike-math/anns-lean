module

public import ANNS.ChapterIII.GlobalLefschetzBracket

/-! # ANNS III.2.126. Powers of the fundamental form on primitive vectors -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

variable {v : P.MixedForm U}
def power (g : Fundamental.Metric b) (v : P.MixedForm U) : ℕ → P.MixedForm U
  | 0 => v
  | j+1 => wedgeE g P U (power g v j)

theorem power_type (hv : P.ofDegree p q v.val) (j : ℕ) :
    P.ofDegree (p+j) (q+j) (power g v j).val := by
  induction j with
  | zero => exact hv
  | succ j ih => exact wedge_type g ih

include h in
theorem lower_power (hg : g.Kahler) (hv : P.ofDegree p q v.val) (hl : lowerE g P U v = 0)
    (j : ℕ) : lowerE g P U (power g v (j+1)) =
      (((j:ℂ)+1)*((n:ℂ)-p-q-j)) • power g v j := by
  induction j with
  | zero =>
    have e := down_up g h hg (v := v) hv
    rw [hl,map_zero,sub_zero] at e
    simp only [Nat.cast_zero,zero_add,sub_zero,one_mul]
    exact e
  | succ j ih =>
    have e := down_up g h hg (v := power g v (j+1)) (power_type g hv (j+1))
    rw [power,sub_eq_iff_eq_add.mp e,ih,map_smul]
    change _ • power g v (j+1) + _ • power g v (j+1) = _
    rw [← add_smul]
    congr 1
    push_cast
    ring

include h in
theorem power_ne_zero (hg : g.Kahler) (hv : P.ofDegree p q v.val) (hl : lowerE g P U v = 0)
    (hne : v ≠ 0) {j : ℕ} (hj : p+q+j ≤ n) : power g v j ≠ 0 := by
  induction j with
  | zero => exact hne
  | succ j ih =>
    intro e
    have hh := lower_power g h hg hv hl j
    rw [e,map_zero] at hh
    have hn : (n:ℂ)-p-q-j ≠ 0 := by
      rw [sub_sub,sub_sub]
      exact sub_ne_zero.mpr (by exact_mod_cast show n ≠ p + (q + j) by omega)
    have hc : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    exact smul_ne_zero (mul_ne_zero hc hn) (ih (by omega)) hh.symm

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
