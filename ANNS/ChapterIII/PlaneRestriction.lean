module

public import ANNS.ChapterIII.PlaneBranches

/-! # ANNS III.2.73. The vertical analytic disc detects the missing linear generator of (x, y²). -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace PlanePair

open PlaneCusp Panel IsLocalRing Along Crossings
open ANNS.ChapterIII.VanishingOrder
open scoped ENat Weierstrass

abbrev slice : O →+* Oka.HolGerm ℂ := vertical.comp Node.center.toRingHom

theorem slice_u : slice u = 0 :=
  (congrArg vertical (Node.center_parameter 0)).trans vertical_x

theorem slice_v : slice v = tau :=
  (congrArg vertical (Node.center_parameter 1)).trans vertical_y

theorem thickened_axis : v ∉ Ideal.span ({u,v ^ 2} : Set O) := by
  have h : Ideal.span ({u,v ^ 2} : Set O) ≤ Ideal.comap slice (Ideal.span {tau ^ 2}) := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|hs)
    · rw [SetLike.mem_coe,Ideal.mem_comap,slice_u]
      exact zero_mem _
    obtain rfl := mem_singleton_iff.mp hs
    rw [SetLike.mem_coe,Ideal.mem_comap,map_pow,slice_v]
    exact Ideal.subset_span (mem_singleton _)
  intro hv
  have e := h hv
  rw [Ideal.mem_comap,slice_v,Ideal.mem_span_singleton,pow_two] at e
  have ht : tau ∣ 1 := (mul_dvd_mul_iff_left tau_ne).mp (by rwa [mul_one])
  exact one_ne_zero (tau_order.symm.trans (pointOrder_zero.mpr (isUnit_of_dvd_one ht)))

theorem tangent_ideal :
    Ideal.span ({u,v ^ 2 - u} : Set O) = Ideal.span ({u,v ^ 2} : Set O) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl|hs)
    · exact Ideal.subset_span (mem_insert _ _)
    obtain rfl := mem_singleton_iff.mp hs
    exact sub_mem (Ideal.subset_span (mem_insert_of_mem _ (mem_singleton _)))
      (Ideal.subset_span (mem_insert _ _))
  apply Ideal.span_le.mpr
  rintro _ (rfl|hs)
  · exact Ideal.subset_span (mem_insert _ _)
  obtain rfl := mem_singleton_iff.mp hs
  have he : v ^ 2 - u ∈ Ideal.span ({u,v ^ 2 - u} : Set O) :=
    Ideal.subset_span (mem_insert_of_mem _ (mem_singleton _))
  have hh := add_mem he (Ideal.subset_span (mem_insert u _))
  rwa [sub_add_cancel] at hh

theorem tangent_defect : maximalIdeal O ≠ Ideal.span ({u,v ^ 2 - u} : Set O) := by
  rw [tangent_ideal]
  intro e
  exact thickened_axis (e ▸ (show v ∈ maximalIdeal O from v_prime.not_isUnit))

end PlanePair

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
