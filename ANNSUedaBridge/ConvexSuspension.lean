module

public import ANNSUedaBridge.ConvexContinuity

/-! # ANNS V.3.6. Pseudoconvex neighborhoods and uniform transverse control. -/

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
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}

abbrev PseudoconvexBasis := Pseudoconvexity.Basis (ℂ × ℂ) S.center

theorem basis_of_linearizable (h : S.germ.Linearizable) : S.PseudoconvexBasis :=
  of_flat S.compact (S.class_beta_iff.mpr h)

/-- Every representative in the window of a point of U has small transverse
coordinate and one more well-defined forward iterate. -/
def Controlled (U : Set S.Surface) : Prop :=
  ∀ p ∈ S.window, S.point p ∈ U → S.germ.Small p.2 ∧ S.f p.2 ∈ S.f.source

theorem controlled_neighborhood : ∃ U : Set S.Surface, IsOpen U ∧ S.center ⊆ U ∧ S.Controlled U := by
  let P := fun w => S.germ.Small w ∧ S.f w ∈ S.f.source
  have hp : ∀ᶠ w in 𝓝 (0:ℂ), P w := by
    have h := S.f.open_source.mem_nhds S.germ.zero
    filter_upwards [h,ball_mem_nhds (0:ℂ) zero_lt_one,S.germ.tendsto.eventually h]
      with w hw he hu
    exact ⟨⟨hw,by simpa only [dist_zero_right] using le_of_lt (mem_ball.mp he)⟩,hu⟩
  have hback : Tendsto S.f.symm (𝓝 0) (𝓝 0) := by
    simpa only [S.germ.symm_zero] using (S.f.continuousAt_symm S.germ.target).tendsto
  obtain ⟨V,hV,ho,hz⟩ := _root_.mem_nhds_iff.mp
    (hp.and ((S.germ.tendsto.eventually hp).and (hback.eventually hp)))
  let W := S.window ∩ Prod.snd ⁻¹' V
  refine ⟨S.point '' W,S.point_open (S.open_window.inter (ho.preimage continuous_snd))
    inter_subset_left,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz',rfl⟩ := S.center_rep hx
    exact ⟨(z,0),⟨S.middle hz',hz⟩,rfl⟩
  rintro p h ⟨q,hq,e⟩
  have he := ((S.point_eq h hq.1).mp e.symm).2
  have ht := hV hq.2
  rcases he with h₁ | h₂ | h₃
  · rw [h₁.2]; exact ht.1
  · rw [h₂.2]; exact ht.2.1
  · have k : S.f.symm q.2 = p.2 := by rw [h₃.2,S.f.left_inv h.2]
    exact k ▸ ht.2.2

theorem PseudoconvexBasis.controlled_neighborhood {S : Data} (h : S.PseudoconvexBasis) :
    ∃ U : Set S.Surface, Local (ℂ × ℂ) U ∧ S.center ⊆ U ∧ S.Controlled U := by
  obtain ⟨W,ho,hz,hs⟩ := S.controlled_neighborhood
  obtain ⟨U,hu,hv,hw⟩ := h _ ho hz
  exact ⟨U,hu,hv,fun _ hx hy => hs _ hx (hw hy)⟩

end Data

end
end ANNS.ChapterIV.Suspension
