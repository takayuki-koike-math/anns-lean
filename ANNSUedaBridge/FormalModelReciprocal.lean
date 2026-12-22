module

public import ANNSUedaBridge.FormalModelLift

/-! # ANNS IV.7.4. Mutually inverse analytic lifts over the identity of the base. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.ChapterIII.SmallCycles SmoothCurve
open Infinitesimal Ueda.Formal Ueda.Geometry
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}
variable {p : S.center}

variable (B : Germ) (hi : p.val ∈ (S.chart a).source)

def toModel : PointMap p (S.centerEquiv p) :=
  S.localLift hi (S.carry_chart hi).1 (S.carry_chart hi).2 (B.regular _ B.zero) B.fixed

def fromModel : PointMap (S.centerEquiv p) p :=
  S.model.localLift (S.carry_chart hi).1 hi (S.carry_chart hi).2.symm
    (B.inverse _ B.target) B.symm_zero

theorem from_to_model :
    (S.fromModel B hi).f ∘ (S.toModel B hi).f =ᶠ[𝓝 p.val] id :=
  S.lift_inverse hi (S.carry_chart hi).1 (S.carry_chart hi).2
    (B.regular _ B.zero) B.fixed (k := B.e.symm)
    (by filter_upwards [B.e.open_source.mem_nhds B.zero] with w hw using B.e.left_inv hw)

theorem to_from_model :
    (S.toModel B hi).f ∘ (S.fromModel B hi).f =ᶠ[𝓝 (S.centerEquiv p).val] id :=
  S.model.lift_inverse (S.carry_chart hi).1 hi (S.carry_chart hi).2.symm
    (B.inverse _ B.target) B.symm_zero (k := B.e)
    (by filter_upwards [B.e.open_target.mem_nhds B.target] with w hw using B.e.right_inv hw)

def localModelEquiv (n : ℕ) :
    PointRing (E := ℂ × ℂ) S.model.center n (S.centerEquiv p) ≃+*
      PointRing (E := ℂ × ℂ) S.center n p :=
  (S.toModel B hi).equiv (S.fromModel B hi) (S.from_to_model B hi) (S.to_from_model B hi) n

theorem toModel_base :
    (S.model.centerRetract (S.centerEquiv p)).f ∘ (S.toModel B hi).f =ᶠ[𝓝 p.val]
      S.model.zeroSection ∘ S.down := by
  filter_upwards [(S.chart a).open_source.mem_nhds hi,
    S.transverse_box hi (S.carry_chart hi).1 (S.carry_chart hi).2 (B.regular _ B.zero)
      B.fixed] with x hx ht
  change S.model.zeroSection (S.model.down (S.model.point ((S.chart a x).1,B.e (S.wcoord a x)))) =
    S.model.zeroSection (S.down x)
  rw [S.model.down_point ht.1,S.down_chart hx]
  rfl

end Data

end
end ANNS.ChapterIV.Suspension
