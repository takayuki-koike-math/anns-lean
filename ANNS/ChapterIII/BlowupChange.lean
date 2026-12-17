module

public import ANNS.ChapterIII.BlowupIncidence
public import ANNS.ChapterIII.HadamardMatrix

/-! # ANNS III.2.15. Holomorphy of the lifted change of coordinates by Hadamard division. -/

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
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

variable [T1Space X]

variable (d a : Center A p n)

open ANNS.Projective ProjectiveAtlas

theorem projective_regular {z : c.space} (hz : c.proj z = p) :
    c.atlas.RegularAt (standard n) (d.direction ∘ c.transport d) z := by
  have hi : z ∈ c.inner.source := c.in_inner.mpr (hz.symm ▸ c.mem)
  have hu : c.e (c.proj z) = 0 := (c.eq_iff (c.in_inner.mp hi)).mpr hz
  obtain ⟨L,hL,h0,he⟩ := matrix_factor (c.analytic d) (c.transition_zero d)
  have hl : c.atlas.Good (fun w ↦ L (c.e (c.proj w))) z :=
    ((c.good (c.in_inner.mp hi)).comp (c.regular z)).postcomp
      (show AnalyticAt ℂ L (c.e (c.proj z)) by rwa [hu])
  obtain ⟨e,hz'⟩ := (Tautological.coordinates (basis n)).cover (c.direction z)
  have hv := (good_normalized (basis n) e hz').comp (c.direction_regular hi)
  apply mk_regular (basis n) (hl.clm_apply hv)
  · change L (c.e (c.proj z)) (normalized (lead e) (c.direction z)) ≠ 0
    rw [hu,h0,← c.tangent_eq]
    exact (map_ne_zero_iff (c.tangent d) (c.tangent d).injective).mpr
      (normalized_ne_zero _ _ hz')
  · filter_upwards [c.inner.open_source.eventually_mem hi] with y hy
    exact c.line_factor d h0 he hy (generator e (c.direction y)).property

theorem transport_regular : c.atlas.Regular d.atlas (c.transport d) := by
  intro z
  by_cases hz : c.proj z = p
  · have hs : c.proj z ∈ d.e.source := hz.symm ▸ d.mem
    have ht : ∀ᶠ y in 𝓝 z, c.transport d y ∈ d.inner.source := by
      filter_upwards [(c.regular z).1.eventually (d.e.open_source.eventually_mem hs)] with y hy
      exact d.in_inner.mpr (by rwa [c.transport_proj])
    apply (d.cover.into_patch (i := true) ht.self_of_nhds ht).mpr
    refine (Tautological.regular_iff (basis n)).mpr ⟨c.projective_regular d hz,?_⟩
    apply ((d.good hs).comp (c.regular z)).congr
    apply Eventually.of_forall
    intro y
    exact ((d.chart_proj _).trans (congrArg d.e (c.transport_proj d y))).symm
  · apply ((d.lift_outside hz).comp (c.regular z)).congr
    filter_upwards [(c.regular z).1.eventually_ne hz] with y hy
    change d.outer.symm (c.proj y) = _
    rw [← c.transport_proj d y]
    exact d.outer.left_inv (d.in_outer.mpr (by rwa [c.transport_proj]))

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
