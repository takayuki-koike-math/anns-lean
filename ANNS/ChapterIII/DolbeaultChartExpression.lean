module

public import ANNS.ChapterIII.DolbeaultChartWords

/-! # ANNS III.2.120. Assembly by the canonical-word calculus of Chapter I -/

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

namespace LaplaceChart
open Wirtinger Paired
variable {Ω : Opens (H m)} {z : H m} {i j : Fin (m*2)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open LocalDolbeault
set_option backward.defeqAttrib.useBackward true

theorem is_expression (l : RSlot m r p q) (S T : First Ω r) (u : Column Ω r) :
    Expression (realDomain Ω) 2 (effect l S T u) (headValue l S T u) := by
  have atom (w : List (Fin (m*2))) (hw : w.length ≤ 2) (v : Column Ω r) :=
    Expression.atom (realDomain Ω).isOpen w hw (entryR_smooth l v)
  have h := ((atom [] (by simp) (S.sq T u)).add
    (Expression.sum Finset.univ (fun i ↦ atom [i] (by simp) (S.low T i u)))).add
    (Expression.sum Finset.univ (fun j ↦ Expression.sum Finset.univ
      (fun i ↦ atom [i,j] (by simp) (S.high T i j u))))
  apply h.congr
  · intro f _ y _
    rfl
  · intro y _ ξ
    simp [topWord,headValue]

theorem head_scalar (G : BaseMetric Ω) (Γ : Square Ω r) {y : Model m} (hy : y ∈ realDomain Ω)
    {ξ : Model m} (hξ : ξ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ l a : RSlot m r p q,
      headValue l (daggerFirst G Γ) (antiFirst Ω r) (basis Ω a) y ξ =
        -(c : ℂ) * (if l = a then 1 else 0) := by
  have hz : Paired.join m y ∈ Ω := hy
  obtain ⟨c,hc,hs⟩ := leading_scalar G Γ hz hξ
  refine ⟨c,hc,fun l a ↦ ?_⟩
  have he := congrArg (coord (relabel m r p q l)) (hs (basis Ω a))
  simp only [map_sum,map_smul,value_basis hz,coord_unit,Equiv.apply_eq_iff_eq,smul_eq_mul] at he
  rw [← he]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
