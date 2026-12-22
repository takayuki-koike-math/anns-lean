module

public import ANNSUeda.Suspension.OverCurve

/-! # ANNS IV.7. Descent of a transverse conjugacy through the nonlinear identifications. -/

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
variable {T : Data} {F : S.Surface → T.Surface} {h k : ℂ → ℂ}

/-- Work on the source where both coordinate values are defined and
the conjugacy identity holds. No invariance of this set is required. -/
def Good (T : Data) (h : ℂ → ℂ) (p : ℂ × ℂ) : Prop :=
  p ∈ S.window ∧ (p.1,h p.2) ∈ T.window ∧ T.f (h p.2) = h (S.f p.2)

theorem good_map (e : S.τ = T.τ) (hp : S.Good T h p) (hq : S.Good T h q)
    (he : S.point p = S.point q) : T.point (p.1,h p.2) = T.point (q.1,h q.2) := by
  apply (T.point_eq hp.2.1 hq.2.1).mpr
  have hr := (S.point_eq hp.1 hq.1).mp he
  refine ⟨by rw [← S.base_eq T e]; exact hr.1,?_⟩
  rcases hr.2 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨a,congrArg h b⟩
  · exact .inr (.inl ⟨by rw [← e]; exact a,(congrArg h b).trans hq.2.2.symm⟩)
  · exact .inr (.inr ⟨by rw [← e]; exact a,(congrArg h b).trans hp.2.2.symm⟩)

def descend (T : Data) (h : ℂ → ℂ) (x : S.Surface) : T.Surface :=
  if a : ∃ p, S.Good T h p ∧ S.point p = x then
    T.point (a.choose.1,h a.choose.2) else T.zeroSection 0

theorem descend_at (e : S.τ = T.τ) (hp : S.Good T h p) :
    S.descend T h (S.point p) = T.point (p.1,h p.2) := by
  have a : ∃ q, S.Good T h q ∧ S.point q = S.point p := ⟨p,hp,rfl⟩
  rw [descend,dite_eq_left a]
  exact S.good_map e a.choose_spec.1 hp a.choose_spec.2

theorem point_nhds
    (hc : ContinuousAt h 0) (h0 : h 0 = 0) :
    Tendsto (fun p : ℂ × ℂ => (p.1,h p.2)) (𝓝 (z,0)) (𝓝 (z,0)) := by
  have hc' : ContinuousAt (fun p : ℂ × ℂ => (p.1,h p.2)) (z,0) :=
    continuousAt_fst.prodMk (hc.comp (f := Prod.snd) (continuous_snd.continuousAt (x := (z,(0:ℂ)))))
  simpa only [h0] using hc'.tendsto

theorem descend_along (e : S.τ = T.τ) (hc : ContinuousAt h 0) (h0 : h 0 = 0)
    (he : T.f ∘ h =ᶠ[𝓝 (0:ℂ)] h ∘ S.f) (hz : z ∈ S.strip) :
    S.Along T (S.descend T h) h z := by
  filter_upwards [S.open_window.mem_nhds (S.middle hz),
    (point_nhds hc h0) (T.open_window.mem_nhds (T.middle (S.strip_eq T e ▸ hz))),
    (continuous_snd.continuousAt (x := (z,(0:ℂ)))).eventually he] with p hp hp' hi
  exact S.descend_at e ⟨hp,hp',hi⟩

end Data

end
end ANNS.ChapterIV.Suspension
