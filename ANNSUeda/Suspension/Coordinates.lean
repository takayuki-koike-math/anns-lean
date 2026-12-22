module

public import ANNSUeda.Suspension.StripQuotient

/-! # ANNS IV.7. Local product charts on the quotient. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

def box (a : ℂ) := S.window ∩ Prod.fst ⁻¹' (S.lattice.liftChart a).target

theorem open_box (a : ℂ) : IsOpen (S.box a) :=
  S.open_window.inter ((S.lattice.liftChart a).open_target.preimage continuous_fst)

theorem box_self (hp : p ∈ S.window) : p ∈ S.box p.1 :=
  ⟨hp,S.lattice.local_homeomorph.self_mem_localInverseAt_target⟩

theorem injective_box (a : ℂ) : InjOn S.point (S.box a) := by
  intro p hp q hq he
  have h := (S.point_eq hp.1 hq.1).mp he
  apply S.related_fiber h
  apply (S.lattice.liftChart a).symm.injOn hp.2 hq.2
  rw [S.lattice.liftChart_symm]
  exact h.1

theorem map_open_box (a : ℂ) : IsOpenMap ((S.box a).domRestrict S.point) := by
  intro U hU
  change IsOpen ((S.point ∘ Subtype.val) '' U)
  rw [image_comp]
  exact S.point_open ((S.open_box a).isOpenMap_subtypeVal _ hU) (by
    rintro _ ⟨p,_,rfl⟩
    exact p.property.1)

def chart (a : ℂ) : OpenPartialHomeomorph S.Surface (ℂ × ℂ) :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict
    (S.injective_box a).toPartialEquiv (S.continuous_point.mono inter_subset_left)
    (S.map_open_box a) (S.open_box a)).symm

theorem chart_inv (a : ℂ) : ((S.chart a).symm : ℂ × ℂ → S.Surface) = S.point := rfl

theorem chart_target (a : ℂ) : (S.chart a).target = S.box a := rfl

theorem chart_window {a : ℂ} {x : S.Surface} (hx : x ∈ (S.chart a).source) :
    S.chart a x ∈ S.window := ((S.chart a).map_source hx).1

theorem point_chart {a : ℂ} {x : S.Surface} (hx : x ∈ (S.chart a).source) :
    S.point (S.chart a x) = x := (S.chart a).left_inv hx

theorem chart_point {a : ℂ} (h : p ∈ S.box a) : S.chart a (S.point p) = p :=
  (S.chart a).right_inv h

end Data

end
end ANNS.ChapterIV.Suspension
