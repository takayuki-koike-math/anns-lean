module

public import ANNSUeda.Suspension.MapOver

/-! # ANNS IV.7. Proposition IV.7.1, construction from a transverse conjugacy. -/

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

theorem inverse_relation (b : Germ) (he : T.f ∘ b.e =ᶠ[𝓝 (0:ℂ)] b.e ∘ S.f) :
    S.f ∘ b.e.symm =ᶠ[𝓝 (0:ℂ)] b.e.symm ∘ T.f := by
  have ht : Tendsto b.e.symm (𝓝 0) (𝓝 0) := by
    simpa only [b.symm_zero] using (b.e.symm.continuousAt b.target).tendsto
  have hs : Tendsto S.f (𝓝 0) (𝓝 0) := by
    simpa only [S.germ.fixed] using (S.germ.e.continuousAt S.germ.zero).tendsto
  filter_upwards [ht.eventually he,b.e.open_target.mem_nhds b.target,
    ht (hs (b.e.open_source.mem_nhds b.zero))] with y hy hy' hv
  simp only [comp_apply,b.e.right_inv hy'] at hy
  simp only [comp_apply,hy,b.e.left_inv hv]

theorem isomorphic_of_conjugate (e : S.τ = T.τ) (c : S.Conjugate T) : S.Isomorphic T := by
  obtain ⟨h,ha,h0,hn,he⟩ := c
  obtain ⟨b,rfl⟩ := Germ.represents ha h0 hn
  let F := S.descend T b.e
  let G := T.descend S b.e.symm
  have hb := b.inverse _ b.target
  have a : ∀ z ∈ S.strip,S.Along T F b.e z :=
    fun _ hz => S.descend_along e ha.continuousAt h0 he hz
  have g : ∀ z ∈ T.strip,T.Along S G b.e.symm z :=
    fun _ hz => T.descend_along e.symm hb.continuousAt b.symm_zero (S.inverse_relation b he) hz
  refine ⟨F,G,S.along_over e ha h0 a,T.along_over e.symm hb b.symm_zero g,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := S.center_rep hx
    apply S.along_inverse hz (a z hz) (g z (S.strip_eq T e ▸ hz)) ha.continuousAt h0
    filter_upwards [b.e.open_source.mem_nhds b.zero] with y hy using b.e.left_inv hy
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := T.center_rep hx
    apply T.along_inverse hz (g z hz) (a z (T.strip_eq S e.symm ▸ hz)) hb.continuousAt b.symm_zero
    filter_upwards [b.e.open_target.mem_nhds b.target] with y hy using b.e.right_inv hy

end Data

end
end ANNS.ChapterIV.Suspension
