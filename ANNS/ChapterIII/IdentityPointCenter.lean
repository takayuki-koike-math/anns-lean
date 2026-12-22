module

public import ANNS.ChapterIII.IdentityPointOpen

/-! # ANNS III.2.71–72. Transporting centered coordinates to the larger manifold -/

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

def pushCenter : Center B (F.e p) n where
  e := F.e.symm.trans c.e
  mem := ⟨F.e.map_source (F.all p),by
    change F.e.symm (F.e p) ∈ c.e.source
    rw [F.left]
    exact c.mem⟩
  zero := by
    change c.e (F.e.symm (F.e p)) = 0
    rw [F.left,c.zero]
  admitted := by
    apply admits_of_inverse
    · intro z hz
      exact (c.good hz.2).comp (F.backward _ hz.1)
    · intro w hw
      exact (F.forward _).comp (c.inverse hw.1)

theorem center_source (x : X) :
    F.e x ∈ (F.pushCenter c).e.source ↔ x ∈ c.e.source := by
  change (F.e x ∈ F.e.target ∧ F.e.symm (F.e x) ∈ c.e.source) ↔ _
  rw [F.left,and_iff_right (F.e.map_source (F.all x))]

theorem center_target : (F.pushCenter c).e.target = c.e.target := by
  ext w
  exact ⟨fun h => h.1,fun h => ⟨h,F.all (c.e.symm w)⟩⟩

theorem center_apply (x : X) : (F.pushCenter c).e (F.e x) = c.e x :=
  congrArg c.e (F.left x)

theorem center_inverse (w : H (n+1)) : (F.pushCenter c).e.symm w = F.e (c.e.symm w) := rfl

end ChartMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.PointChart
