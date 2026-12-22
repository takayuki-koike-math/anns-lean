module

public import ANNSUeda.Suspension.Along

/-! # ANNS IV.7. A compatible product map is holomorphic over the base and preserves plaques. -/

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

theorem along_hol (e : S.τ = T.τ) (hz : z ∈ S.strip) (a : S.Along T F h z)
    (hc : AnalyticAt ℂ h 0) (h0 : h 0 = 0) :
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ F (S.point (z,0)) := by
  let g := fun p : ℂ × ℂ => (p.1,h p.2)
  have hg : ContDiffAt ℂ ∞ g (z,0) :=
    contDiffAt_fst.prodMk (hc.contDiffAt.comp (z,0) contDiffAt_snd)
  have hp : g (z,0) ∈ T.window := ⟨S.strip_eq T e ▸ hz,by change h 0 ∈ _; rw [h0]; exact T.germ.zero⟩
  have hu := contMDiffAt_of_mem_maximalAtlas (S.chart_maximal z) (S.point_source hz)
  have hs : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (T.point ∘ g)
      (S.chart z (S.point (z,0))) := by
    rw [S.point_zero_chart hz]
    exact (T.point_hol hp).comp _ hg.contMDiffAt
  exact (hs.comp _ hu).congr_of_eventuallyEq (S.along_chart hz a)

theorem along_over (e : S.τ = T.τ) (hc : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (a : ∀ z ∈ S.strip, S.Along T F h z) : S.Over T F := by
  have aux {z : ℂ} (hz : z ∈ S.strip) :
      ∀ᶠ x in 𝓝 (S.point (z,0)), T.down (F x) = S.down x ∧
        T.wcoord z (F x) = h (S.wcoord z x) := by
    have hb := T.box_self (T.middle (S.strip_eq T e ▸ hz : z ∈ T.strip))
    filter_upwards [S.along_chart hz (a _ hz),
      (S.chart z).open_source.mem_nhds (S.point_source hz),
      (S.chart_tendsto hz) ((point_nhds (z := z) hc.continuousAt h0)
        ((T.open_box _).mem_nhds hb))] with x hx hx' hp
    rw [hx,T.down_point hp.1,T.wcoord_point hp,S.down_chart hx',S.base_eq T e]
    exact ⟨rfl,rfl⟩
  constructor
  · intro t
    obtain ⟨z,hz,hl,hr⟩ := S.fundamental t
    have hs := S.contains hl hr.le
    rw [← hz,← S.point_zero hs,← S.zero_eq T e hs]
    exact S.along_at (a _ hs) h0
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := S.center_rep hx
    exact S.along_hol e hz (a _ hz) hc h0
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := S.center_rep hx
    exact (aux hz).mono (fun _ hh => hh.1)
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := S.center_rep hx
    refine ⟨z,z,S.point_source hz,?_,{x | T.wcoord z (F x) = h (S.wcoord z x)},
      (aux hz).mono (fun _ hh => hh.2),fun _ hy _ hv he =>
        hy.trans ((congrArg h he).trans hv.symm)⟩
    rw [S.along_at (a _ hz) h0]
    exact T.point_source (S.strip_eq T e ▸ hz)

end Data

end
end ANNS.ChapterIV.Suspension
