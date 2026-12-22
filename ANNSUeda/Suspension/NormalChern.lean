module

public import ANNSUeda.Suspension.NormalGauge

/-! # ANNS IV.7. Vanishing of the integral Chern class of the actual normal coordinate system. -/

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

open ANNS.CousinData ANNS.ChapterII ANNS.ChapterII.ContinuousAtlas
open SmoothCurve

/-- The generator of the normal line is dual to the generator of the
conormal. The transition acting on fibre coordinates therefore uses the
inverse of the change between these generators. -/
theorem normal_frame_inverse (hu : ‖S.μ‖ = 1) (a b : ℂ)
    (x : ↥((S.system hu).patches a ∩ (S.system hu).patches b)) :
    ((S.system hu).normalCocycle.val a b x : ℂ) =
      (S.normalCoordinates.transition a b x.val : ℂ)⁻¹ := by
  rw [S.normal_derivative (x := x.val) (a := a) (b := b) x.property.1 x.property.2,
    S.change_deriv (S.chart_related x.property.1 x.property.2)]
  simp only [System.normalCocycle,Subgroup.coe_inv, Pi.inv_apply,
    LocallyConstant.inv_apply,Circle.coe_inv]
  rw [S.center_value hu a b x]

def productGauge : Change S.normalCoordinates (Transition.productAtlas S.center).cocycle ℂ where
  W := S.patch
  opened := S.normalCoordinates.isOpen_U
  cover := S.normalCoordinates.cover
  l := id
  r := fun _ => ()
  left _ := Subset.rfl
  right _ _ _ := trivial
  ψ := S.localGauge
  cont := S.gauge_on

theorem compatible : S.productGauge.Compatible := by
  apply S.productGauge.compatible_iff.mpr
  intro a b x _ _
  change S.localGauge a x * ((S.localGauge a x)⁻¹ * S.localGauge b x) = 1 * S.localGauge b x
  group

theorem normal_cech :
    cech (X := TopCat.of S.center) S.normalCoordinates = 0 :=
  (cech_eq_of_change (X := TopCat.of S.center) S.productGauge S.compatible).trans
    (cech_product (TopCat.of S.center))

instance compactCenter : CompactSpace S.center := isCompact_iff_compactSpace.mp S.compact

theorem normal_chern :
    chern (X := TopCat.of S.center) S.normalCoordinates = 0 :=
  ((ExponentialSequence.example_3_86 (TopCat.of S.center)).map_eq_zero_iff).mpr S.normal_cech

end Data

end
end ANNS.ChapterIV.Suspension
