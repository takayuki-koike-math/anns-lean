module

public import ANNS.ChapterIII.PoincareCoverCharts

/-! # ANNS v1.2 p.516. The overlap of any two sheets is locally a disk automorphism -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.PoincareDescent

open ANNS.ChapterIII.Uniformization (unit inside center flip flip_zero flip_self flip_flip
  flip_mem flip_analytic denominator)

open ComplexTangent Atlas Tangent FubiniStudy
open Hypersurface (plane)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)


variable {x : X} {i j : Y}

/-- No connectedness of the entire overlap is required. -/
theorem local_deck (hi : x ∈ (liftChart hp u i).source) (hj : x ∈ (liftChart hp u j).source) :
    ∃ d : diskAtlas.Biholo diskAtlas, d.e (sheet hp u i x) = sheet hp u j x ∧
      ⇑((liftChart hp u i).symm.trans (liftChart hp u j)) =ᶠ[𝓝 (liftChart hp u i x)]
        vector d.e := by
  obtain ⟨d,hd,he⟩ := deck_at hp u
    ((sheet_proj hp u i hi.1).trans (sheet_proj hp u j hj.1).symm)
  refine ⟨d,hd,?_⟩
  have hc : ContinuousAt (d.e ∘ diskChart.symm) (liftChart hp u i x) :=
    d.hol.continuous.continuousAt.comp
      (diskChart.symm.continuousAt (diskChart.map_source hi.2))
  have hmem : (d.e ∘ diskChart.symm) (liftChart hp u i x) ∈ (sheet hp u j).target := by
    change d.e (diskChart.symm (diskChart (sheet hp u i x))) ∈ _
    rw [diskChart.left_inv (disk_source (sheet hp u i x)),hd]
    exact (sheet hp u j).map_source hj.1
  filter_upwards [hc.preimage_mem_nhds ((sheet hp u j).open_target.mem_nhds hmem)] with z hz
  change diskChart (sheet hp u j ((sheet hp u i).symm (diskChart.symm z))) =
    diskChart (d.e (diskChart.symm z))
  have heq : (sheet hp u i).symm (diskChart.symm z) =
      (sheet hp u j).symm (d.e (diskChart.symm z)) := by
    rw [sheet_inverse hp u i,sheet_inverse hp u j]
    exact (congrFun he (diskChart.symm z)).symm
  rw [heq]
  exact congrArg diskChart ((sheet hp u j).right_inv hz)

theorem coefficient_change (hi : x ∈ (liftChart hp u i).source)
    (hj : x ∈ (liftChart hp u j).source) :
    coefficient (-1) 2 (liftChart hp u i x) =
      ‖fderiv ℂ ((liftChart hp u i).symm.trans (liftChart hp u j))
        (liftChart hp u i x) (Pi.single 0 1) 0‖ ^ 2 * coefficient (-1) 2 (liftChart hp u j x) := by
  obtain ⟨d,hd,he⟩ := local_deck hp u hi hj
  have e := disk_invariant d (sheet hp u i x)
  rw [hd] at e
  rw [he.fderiv_eq (𝕜:=ℂ)]
  exact e

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
