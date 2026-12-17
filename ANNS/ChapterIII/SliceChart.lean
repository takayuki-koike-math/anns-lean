module

public import ANNS.ChapterIII.AdaptedSlice

/-! # ANNS III.2.7. Open coordinate charts on the original subspace topology -/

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

open Atlas
namespace Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace Frame

variable (a : Frame A p m r) (b : Frame A q n s) {v : H m} {u : S}

def chart : OpenPartialHomeomorph S (H m) where
  toFun u := first m r (a.e u.val)
  invFun := a.param
  source := a.src
  target := a.tgt
  map_source' _ := a.into
  map_target' _ := a.back
  left_inv' u hu := by
    apply Subtype.ext
    rw [a.param_val (a.into hu),a.coord_eq hu,a.e.left_inv hu]
  right_inv' v hv := by rw [a.insert_param hv,first_incl]
  open_source := a.e.open_source.preimage continuous_subtypeVal
  open_target := a.e.open_target.preimage (incl m r).continuous
  continuousOn_toFun := (first m r).continuous.comp_continuousOn
    (a.e.continuousOn.comp continuous_subtypeVal.continuousOn (fun _ h ↦ h))
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (a.e.continuousOn_symm.comp (incl m r).continuous.continuousOn
      (fun _ h ↦ h)).congr (fun _ h ↦ a.param_val h)

abbrev inner : Chart S := ⟨m,a.chart⟩
abbrev outer : Chart X := ⟨m+r,a.e⟩

theorem here : p ∈ a.chart.source := a.mem

theorem center : a.chart p = 0 := by
  change first m r (a.e p.val) = 0
  rw [a.zero,map_zero]

theorem in_source (hu : u ∈ a.chart.source) : u.val ∈ a.e.source := hu

theorem coord_inclusion (hu : u ∈ a.chart.source) :
    Chart.coord a.inner a.outer Subtype.val =ᶠ[𝓝 (a.chart u)] incl m r :=
  (a.chart.open_target.eventually_mem (a.chart.map_source hu)).mono fun _ hv ↦ a.insert_param hv

theorem inclusion (hu : u ∈ a.chart.source) :
    Chart.RegularAt a.inner a.outer Subtype.val u :=
  ⟨continuous_subtypeVal.continuousAt,((incl m r).analyticAt (a.chart u)).congr
    (a.coord_inclusion hu).symm⟩

theorem transition (ha : u ∈ a.chart.source) (hb : u ∈ b.chart.source) :
    Chart.RegularAt a.inner b.inner id u := by
  have h : Chart.RegularAt a.inner b.outer Subtype.val u :=
    (a.admitted.transition b.admitted (a.in_source ha) (b.in_source hb)).comp
      (a.inclusion ha) ha (a.in_source ha)
  exact ⟨continuousAt_id,((first n s).analyticAt _).comp h.2⟩

end Frame

end Slice

end ANNS.ChapterIII.ComplexGeometry
