module

public import ANNSUeda.Suspension.ContactOrder

/-! # ANNS IV.7. A hypothetical order k refinement, with fixed first jet. -/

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

structure Higher (k : ℕ) where
  tangent : S.μ = 1
  J : Type
  Ω : Set S.Surface
  B : System S.center J Ω
  ι : J → ℂ
  matched : (S.system (by rw [tangent,norm_one])).Matches B ι
  order : B.Order k

theorem higher_of_order (hm : S.μ = 1) (hk : 0 < k) (ho : HasOrder S.center k) :
    Nonempty (S.Higher k) := by
  have hu : ‖S.μ‖ = 1 := by rw [hm,norm_one]
  obtain ⟨J,Ω,B,ι,hb,h⟩ := (System.attains_iff S.smooth S.compact (S.order hu) hk).mpr ho
  exact ⟨⟨hm,J,Ω,B,ι,hb,h⟩⟩

namespace Higher
variable {S} (L : Higher S k) {i j : L.J}

def onPatch (i : L.J) (z : ℂ) := S.point (z,0) ∈ L.B.domain i

def valueAt (i : L.J) (z w : ℂ) := L.B.coord i (S.point (z,w))

theorem first (hz : z ∈ S.strip) (hi : L.onPatch i z) :
    HasDerivAt (L.valueAt i z) 1 0 := by
  have h := Lift.first_jet L.matched hz hi
  rw [S.unipotent_factor L.tangent] at h
  exact h

theorem regular (hz : z ∈ S.strip) (hi : L.onPatch i z) :
    ContDiffAt ℂ ∞ (L.B.coord i ∘ S.point) (z,0) := by
  have h₁ := (L.B.holomorphic i).contMDiffAt ((L.B.isOpen i).mem_nhds hi)
  exact (h₁.comp _ (S.point_hol (S.middle hz))).contDiffAt

theorem hol (hz : z ∈ S.strip) (hi : L.onPatch i z) : AnalyticAt ℂ (L.valueAt i z) 0 := by
  apply Jet.analytic
  exact (L.regular hz hi).comp 0 (contDiffAt_const.prodMk contDiffAt_id)

theorem diff_mem {x : S.Surface} (hx : x ∈ S.center)
    (hi : x ∈ L.B.domain i) (hj : x ∈ L.B.domain j) :
    SmoothCurve.germ L.B.toCover i x hi - SmoothCurve.germ L.B.toCover j x hj ∈
      ideal S.center x ^ (k+1) := by
  have h := L.order j i x ⟨hx,hj,hi⟩
  have e : L.B.transition j i x = 1 :=
    (L.matched.transition j i x ⟨hj,hi⟩).trans (S.unipotent_factor L.tangent _ _)
  rwa [e,show scalar x 1 = 1 from rfl,one_mul] at h

end Higher

end Data

end
end ANNS.ChapterIV.Suspension
