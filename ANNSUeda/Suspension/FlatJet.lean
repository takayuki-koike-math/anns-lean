module

public import ANNSUeda.Suspension.InputJet

/-! # ANNS IV.7. Normalizing the finite jets on the strip by the actual flat character. -/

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

open SmoothCurve
variable {k : ℕ}

structure FlatJet (k : ℕ) where
  unitary : ‖S.μ‖ = 1
  J : Type
  Ω : Set S.Surface
  B : System S.center J Ω
  ι : J → ℂ
  matched : (S.system unitary).Matches B ι
  order : B.Order k

theorem flat_jet (hu : ‖S.μ‖ = 1) (hk : 0 < k) (ho : HasOrder S.center k) :
    Nonempty (S.FlatJet k) := by
  obtain ⟨J,Ω,B,ι,hb,h⟩ := (System.attains_iff S.smooth S.compact (S.order hu) hk).mpr ho
  exact ⟨⟨hu,J,Ω,B,ι,hb,h⟩⟩

namespace FlatJet
variable {S} (L : FlatJet S k) {i j : L.J}

def patch (i : L.J) (z : ℂ) := S.point (z,0) ∈ L.B.domain i

theorem available (hz : z ∈ S.strip) : ∃ i,L.patch i z :=
  mem_iUnion.mp (L.B.covers ((S.point_center (S.middle hz)).mpr rfl))

def twist (i : L.J) (z : ℂ) := S.factor (z,0) (S.chart (L.ι i) (S.point (z,0)))

def coord (i : L.J) (z w : ℂ) := L.twist i z * L.B.coord i (S.point (z,w))

theorem first (hz : z ∈ S.strip) (hi : L.patch i z) :
    HasDerivAt (L.coord i z) 1 0 := by
  have ha := L.matched.sub i hi
  have hp := S.middle hz
  have h := S.factor_mul hp hp
    ((S.point_eq hp (S.chart_window ha)).mp (S.point_chart ha).symm)
    ((S.point_eq (S.chart_window ha) hp).mp (S.point_chart ha))
  rw [S.factor_self] at h
  exact h ▸ (Lift.first_jet L.matched hz hi).const_mul (L.twist i z)

theorem regular (hz : z ∈ S.strip) (hi : L.patch i z) :
    ContDiffAt ℂ ∞ (L.B.coord i ∘ S.point) (z,0) :=
  (((L.B.holomorphic i).contMDiffAt ((L.B.isOpen i).mem_nhds hi)).comp _
    (S.point_hol (S.middle hz))).contDiffAt

theorem hol (hz : z ∈ S.strip) (hi : L.patch i z) :
    AnalyticAt ℂ (L.coord i z) 0 :=
  analyticAt_const.mul (Jet.analytic ((L.regular hz hi).comp 0
    (contDiffAt_const.prodMk contDiffAt_id)))

theorem equation (hz : z ∈ S.strip) (hi : L.patch i z) (hj : L.patch j z) :
    L.twist i z * L.B.transition i j (S.point (z,0)) = L.twist j z := by
  have ha := L.matched.sub i hi
  have hb := L.matched.sub j hj
  have hp := S.middle hz
  rw [L.matched.transition i j _ ⟨hi,hj⟩]
  exact S.factor_mul hp (S.chart_window hb)
    ((S.point_eq hp (S.chart_window ha)).mp (S.point_chart ha).symm) (S.chart_related ha hb)

theorem locally (hz : z ∈ S.strip) (hi : L.patch i z) :
    ∀ᶠ u in 𝓝 z,L.twist i u = L.twist i z := by
  have hp : ContinuousAt (fun u : ℂ => (u,(0:ℂ))) z :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hp.eventually (S.index_change (S.middle hz) (a := L.ι i)
    (L.matched.sub i hi))] with y hy
  exact congrArg (S.μ ^ ·) hy

end FlatJet

end Data

end
end ANNS.ChapterIV.Suspension
