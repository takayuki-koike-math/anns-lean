module

public import ANNS.ChapterIII.ConstantFlatFrame

/-! # ANNS III.2.126. On a connected open set all closed scalar forms of degree zero are multiples of one -/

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

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
open Dolbeault
set_option maxHeartbeats 1300000


local notation "P₁" => ProductBundle.bundle A 1
local notation "u₁" => IsUnitaryFlat.trivial A 1

theorem multiple_of_unit [ConnectedSpace U] {v : Pieces P₁ U 0}
    (hv : differential (u₁).metric U 0 v = 0) :
    ∃ z : ℂ, z • oneOn A U = zeroPieces P₁ U v := by
  obtain ⟨s,hs,_⟩ := (P₁).form_to_smooth (zeroPieces P₁ U v)
  have hc := parallel_of_closed u₁ hs (by
    rw [← zero_assemble,← assemble_d,hv,map_zero])
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  let z := (show H 1 from s.val x) 0
  have he (y : U) : s.val y = z • ((1 : H 1) : Bundle.Trivial X (H 1) y.val) := by
    funext i
    fin_cases i
    change _ = z * (1 : ℂ)
    rw [mul_one]
    exact (scalar_local hc).apply_eq_of_preconnectedSpace y x
  refine ⟨z,Form.point_ext fun a y ha hy i ↦ ?_⟩
  rw [Form.point_smul,hs a y ha hy i,represents_one A U a y ha hy i,
    he ⟨y,hy⟩,map_smul,Pi.smul_apply,map_smul]

include g in
theorem scalar_rank :
    letI := b.charted
    (diagram u₁ b).RankOne := by
  let := b.charted
  intro U hU
  let v := (scalarFrame g).sec U
  have e : v ≠ 0 := fun h ↦ (scalarFrame g).nonzero U
    (Set.nonempty_coe_sort.mp inferInstance) (congrArg Subtype.val h)
  apply (finrank_eq_one_iff_of_ne_zero v e).mpr
  apply top_unique
  intro w _
  obtain ⟨z,hz⟩ := multiple_of_unit (A := A) (U := U) (v := w.val) w.property
  refine Submodule.mem_span_singleton.mpr ⟨z,Subtype.ext ((zeroPieces P₁ U).injective ?_)⟩
  change z • zeroPieces P₁ U ((zeroPieces P₁ U).symm (oneOn A U)) = _
  rwa [Equiv.apply_symm_apply]

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
