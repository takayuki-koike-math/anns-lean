module

public import ANNSUeda.Suspension.JetAgreement

/-! # ANNS IV.7. The global holomorphic jet coefficient on the strip. -/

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

namespace Higher
variable {S} (L : Higher S k) {i j : L.J}

theorem exists_patch (hz : z ∈ S.strip) : ∃ i, L.onPatch i z :=
  mem_iUnion.mp (L.B.covers ((S.point_center (S.middle hz)).mpr rfl))

def coefficient (z : ℂ) :=
  if hz : z ∈ S.strip then
    iteratedDeriv k (L.valueAt (L.exists_patch hz).choose z) 0 else 0

theorem coefficient_eq (hz : z ∈ S.strip) (hi : L.onPatch i z) :
    L.coefficient z = iteratedDeriv k (L.valueAt i z) 0 := by
  rw [coefficient,dite_eq_left hz]
  exact L.common hz (L.exists_patch hz).choose_spec hi

theorem coefficient_hol (hz : z ∈ S.strip) : ContDiffAt ℂ 1 L.coefficient z := by
  obtain ⟨a,ha⟩ := L.exists_patch hz
  have hp : ContDiffAt ℂ ∞ (fun v : ℂ => (v,(0:ℂ))) z :=
    contDiffAt_id.prodMk contDiffAt_const
  have hv := (Jet.vertical_smooth (L.regular hz ha) k).comp
    (f := fun v : ℂ => (v,(0:ℂ))) z hp
  have ht := (S.point_hol (S.middle hz)).continuousAt
  apply (hv.of_le (by simp)).congr_of_eventuallyEq
  filter_upwards [S.open_strip.mem_nhds hz,hp.continuousAt
    (ht ((L.B.isOpen a).mem_nhds ha))] with v hv hv'
  exact L.coefficient_eq hv hv'

theorem same_jet (hz : z ∈ S.strip) (hu : u ∈ S.strip)
    (he : S.point (z,0) = S.point (u,0))
    (ha : ∀ᶠ w in 𝓝 (0:ℂ), S.point (z,w) = S.point (u,w)) :
    L.coefficient z = L.coefficient u := by
  obtain ⟨a,h⟩ := L.exists_patch hz
  have h' : L.onPatch a u := by unfold onPatch;rw [← he];exact h
  have hh : L.valueAt a z =ᶠ[𝓝 (0:ℂ)] L.valueAt a u := by
    filter_upwards [ha] with w hw
    exact congrArg (L.B.coord a) hw
  rw [L.coefficient_eq hz h,L.coefficient_eq hu h']
  exact (hh.iteratedDeriv k).eq_of_nhds

end Higher

end Data

end
end ANNS.ChapterIV.Suspension
