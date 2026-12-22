module

public import ANNS.ChapterIII.IdentityPointCenter

/-! # ANNS III.2.71–72. The induced map keeps every projective direction -/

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

/-- Keep the direction in the transported coordinates. -/
def send : Points p n → Points (F.e p) n
  | .outside x hx => .outside (F.e x) (fun e => hx (F.injective e))
  | .above ℓ => .above ℓ

def back : Points (F.e p) n → Points p n
  | .outside y _ => place p (F.e.symm y) (reference n)
  | .above ℓ => .above ℓ

theorem back_send (z : Points p n) : F.back (F.send z) = z := by
  cases z with
  | outside x hx => simp [send,back,F.left,place,hx]
  | above _ => rfl

theorem send_base (z : Points p n) : base (F.send z) = F.e (base z) := by
  cases z <;> rfl

theorem back_base (z : Points (F.e p) n) : base (F.back z) = F.e.symm (base z) := by
  cases z with
  | outside _ _ => exact base_place _ _
  | above _ => exact (F.left p).symm

theorem full_send (z : Points (F.e p) n) : z ∈ range (F.send (p := p) (n := n)) ↔
    base z ∈ F.e.target := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [F.send_base]
    exact F.e.map_source (F.all _)
  · intro h
    by_cases hp : base z = F.e p
    · obtain ⟨ℓ,rfl⟩ := fiber z hp
      exact ⟨.above ℓ,rfl⟩
    refine ⟨F.back z,(away_inj hp ?_).symm⟩
    rw [F.send_base,F.back_base,F.e.right_inv h]

theorem to_local (z : Points p n) : (F.pushCenter c).toLocal (F.send z) = c.toLocal z := by
  cases z with
  | above _ => rfl
  | outside x hx =>
    simp only [send,Center.toLocal,F.center_apply]

end ChartMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.PointChart
