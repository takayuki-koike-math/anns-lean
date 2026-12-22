module

public import ANNS.ChapterIII.IdentityPointForward

/-! # ANNS III.2.71–72. Holomorphic inverse on the full open image -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.PointChart

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
open Atlas PointBlowup ComplexTangent
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {A : Atlas X} {B : Atlas Y} {p : X}
namespace ChartMap
variable (F : ChartMap A B) (c : Center A p n)
variable [T1Space X] [T1Space Y]

theorem range_up :
    range (F.up c) = (F.pushCenter c).proj ⁻¹' F.e.target :=
  Set.ext fun z => F.full_send z

theorem open_up : IsOpen (range (F.up c)) := by
  rw [F.range_up c]
  exact F.e.open_target.preimage (F.pushCenter c).regular.continuous

theorem down_regular (z : c.space) :
    (F.pushCenter c).atlas.RegularAt c.atlas (F.down c) (F.up c z) := by
  let d := F.pushCenter c
  have hmem := (F.open_up c).eventually_mem (mem_range_self z)
  by_cases hz : c.proj z = p
  · have h : z ∈ c.inner.source := c.in_inner.mpr (hz.symm ▸ c.mem)
    have hu := (F.up_in c z).mpr h
    have ht : d.inner (F.up c z) ∈ c.inner.target := by
      rw [show d.inner (F.up c z) = c.inner z from F.inner_up _ _]
      exact c.inner.map_source h
    apply ((c.inner_inv ht).comp (d.inner_hol hu)).congr
    filter_upwards [hmem,d.inner.open_source.eventually_mem hu] with y hy ha
    obtain ⟨v,rfl⟩ := hy
    change c.inner.symm ((F.pushCenter c).inner (F.up c v)) = F.down c (F.up c v)
    rw [F.down_up,F.inner_up]
    exact c.inner.left_inv ((F.up_in c v).mp ha)
  · have hu := (F.up_out c z).mpr (c.in_outer.mpr hz)
    have ht : d.proj (F.up c z) ∈ F.e.target := by
      change (F.pushCenter c).proj (F.up c z) ∈ F.e.target
      rw [F.up_proj]
      exact F.e.map_source (F.all _)
    have hb : F.e.symm (d.proj (F.up c z)) ≠ p := by
      change F.e.symm ((F.pushCenter c).proj (F.up c z)) ≠ p
      rwa [F.up_proj,F.left]
    apply ((c.lift_outside hb).comp (F := F.e.symm ∘ d.proj) (x := F.up c z)
      ((F.backward _ ht).comp (d.regular _))).congr
    filter_upwards [hmem,d.outer.open_source.eventually_mem hu] with y hy ha
    obtain ⟨v,rfl⟩ := hy
    change c.outer.symm (F.e.symm ((F.pushCenter c).proj (F.up c v))) = F.down c (F.up c v)
    rw [F.up_proj,F.left,F.down_up]
    exact c.outer.left_inv ((F.up_out c v).mp ha)

end ChartMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.PointChart
