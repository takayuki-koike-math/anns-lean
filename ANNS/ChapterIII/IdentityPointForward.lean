module

public import ANNS.ChapterIII.IdentityPointFiber

/-! # ANNS III.2.71–72. Holomorphicity on the inner and outer blow-up charts -/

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

abbrev up : c.space → (F.pushCenter c).space := F.send

abbrev down : (F.pushCenter c).space → c.space := F.back

theorem up_proj (z : c.space) : (F.pushCenter c).proj (F.up c z) = F.e (c.proj z) :=
  F.send_base z

theorem down_up (z : c.space) : F.down c (F.up c z) = z := F.back_send z

theorem inner_up (z : c.space) : (F.pushCenter c).inner (F.up c z) = c.inner z :=
  F.to_local c z

theorem up_in (z : c.space) : F.up c z ∈ (F.pushCenter c).inner.source ↔ z ∈ c.inner.source := by
  rw [Center.in_inner,F.up_proj,F.center_source,Center.in_inner]

theorem up_out (z : c.space) : F.up c z ∈ (F.pushCenter c).outer.source ↔ z ∈ c.outer.source := by
  rw [Center.in_outer,F.up_proj,Center.in_outer,ne_eq,ne_eq,F.injective.eq_iff]

theorem up_regular : c.atlas.Regular (F.pushCenter c).atlas (F.up c) := by
  intro z
  let d := F.pushCenter c
  by_cases hz : c.proj z = p
  · have h : z ∈ c.inner.source := c.in_inner.mpr (hz.symm ▸ c.mem)
    have ht : c.inner z ∈ d.inner.target :=
      F.inner_up c z ▸ d.inner.map_source ((F.up_in c z).mpr h)
    apply ((d.inner_inv ht).comp (c.inner_hol h)).congr
    filter_upwards [c.inner.open_source.eventually_mem h] with y hy
    change d.inner.symm (c.inner y) = F.up c y
    rw [← F.inner_up]
    exact d.inner.left_inv ((F.up_in c y).mpr hy)
  · have ht : F.e (c.proj z) ≠ F.e p := fun e => hz (F.injective e)
    apply ((d.lift_outside ht).comp (F := F.e ∘ c.proj) (x := z)
      ((F.forward _).comp (c.regular z))).congr
    filter_upwards [(c.regular z).1.eventually_ne hz] with y hy
    change d.outer.symm (F.e (c.proj y)) = F.up c y
    rw [← F.up_proj]
    exact d.outer.left_inv ((F.up_out c y).mpr (c.in_outer.mpr hy))

end ChartMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.PointChart
