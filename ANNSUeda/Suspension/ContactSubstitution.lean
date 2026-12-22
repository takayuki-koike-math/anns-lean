module

public import ANNSUeda.Suspension.Contact

/-! # ANNS IV.7. Change of a leading coefficient under a transverse substitution. -/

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

namespace Jet
variable {F G H f : ℂ → ℂ} {n : ℕ}

/-- Taylor substitution without a common radius or a global Taylor series. -/
theorem substitute (h0 : f 0 = 0) (ha : AnalyticAt ℂ f 0)
    (hf : AnalyticAt ℂ F 0) (c : Contact f id n H) :
    ∃ L, Contact (F ∘ f) F n L ∧ L 0 = deriv F 0 * H 0 := by
  induction n generalizing H F with
  | zero =>
    have hv : H 0 = 0 := by simpa [h0] using c.2.self_of_nhds.symm
    have h : AnalyticAt ℂ F (f 0) := by rwa [h0]
    refine ⟨fun w => F (f w) - F w,⟨(h.comp ha).sub hf,?_⟩,by simp [h0,hv]⟩
    filter_upwards with w
    simp
  | succ n ih =>
    let A := dslope F 0
    have hA : AnalyticAt ℂ A 0 := hf.dslope _
    have hA' : AnalyticAt ℂ A (f 0) := by rwa [h0]
    have hc : Contact f id n (fun w => w * H w) := by
      refine ⟨analyticAt_id.mul c.1,?_⟩
      filter_upwards [c.2] with w hw
      rw [hw,pow_succ,mul_assoc]
    obtain ⟨L,hL,he⟩ := ih hA hc
    refine ⟨fun w => A (f w) * H w + L w,⟨((hA'.comp ha).mul c.1).add hL.1,?_⟩,?_⟩
    · filter_upwards [hL.2,c.2] with w hw hc'
      change A (f w) - A w = w^n * L w at hw
      change f w - w = _ at hc'
      have h1 : f w * A (f w) = F (f w) - F 0 := slope _ _
      have h2 : w * A w = F w - F 0 := slope _ _
      change F (f w) - F w = _
      calc
        _ = f w * A (f w) - w * A w := by rw [h1,h2];ring
        _ = (f w - w) * A (f w) + w * (A (f w) - A w) := by ring
        _ = _ := by rw [hw,hc',pow_succ];ring
    · simp [he,h0,A,dslope_same]

theorem jump (h0 : f 0 = 0) (ha : AnalyticAt ℂ f 0) (hf : AnalyticAt ℂ F 0)
    (hd : HasDerivAt F 1 0) (c : Contact f id n H) :
    iteratedDeriv n (F ∘ f) 0 - iteratedDeriv n F 0 = (n.factorial:ℂ) * H 0 := by
  obtain ⟨L,hL,hv⟩ := substitute h0 ha hf c
  rw [leading ((show AnalyticAt ℂ F (f 0) by rwa [h0]).comp ha) hf hL,hv,hd.deriv,one_mul]

end Jet

end
end ANNS.ChapterIV.Suspension
