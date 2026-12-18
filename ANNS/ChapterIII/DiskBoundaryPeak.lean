module

public import ANNS.ChapterIII.FiniteDiskFamily

/-! # ANNS III.2.90. Maximizers of the perturbed family lie over the boundary circle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

variable {K : Set (ℂ × H n)} {p : ℂ × H n}

namespace DiskFamily

variable (Hk : DiskFamily K)
include Hk

theorem tilted_peak (hu : IsOpen U) (hi : MapsTo Prod.snd K U)
    (hc : ContinuousOn G U) (hp : Psh U (Plane.ofReal G)) (he : 0 < ε) :
    ∃ p ∈ boundary K,IsMaxOn (tilted G ε) K p := by
  obtain ⟨⟨w,y⟩,hk,hw⟩ := Hk.boundary_mem
  obtain ⟨⟨z,x⟩,hz,hm⟩ :=
    (tilted_upper he hc hi).exists_isMaxOn ⟨(w,y),hk⟩ Hk.compact
  have hn : z ≠ 0 := by
    intro e
    subst z
    have h : tilted G ε (w,y) ≤ tilted G ε (0,x) := hm hk
    rw [tilted_zero,tilted_unit (z := w) G ε y hw] at h
    exact (WithBot.bot_lt_coe _).not_ge h
  refine ⟨(z,x),⟨hz,(Hk.bound _ hz).eq_of_not_lt ?_⟩,hm⟩
  intro h
  obtain ⟨γ,ha,hy,hγ⟩ := Hk.lift _ hz hn h
  have hx : γ z ∈ U := hy.symm ▸ hi hz
  apply no_peak hu hc hp ha hx hn he
  filter_upwards [hγ,eventually_ne_nhds hn] with t ht ht'
  have ht'' : tilted G ε (t,γ t) ≤ tilted G ε (z,x) := hm ht
  rw [tilted_real G ε (γ t) ht',tilted_real G ε x hn,WithBot.coe_le_coe] at ht''
  change γ z = x at hy
  change G (γ t) + ε * barrier t ≤ G (γ z) + ε * barrier z
  rwa [hy]

theorem le_boundary (hu : IsOpen U) (hi : MapsTo Prod.snd K U)
    (hc : ContinuousOn G U) (hp : Psh U (Plane.ofReal G))
    (hm : IsMaxOn (G ∘ Prod.snd) (boundary K) p)
    {t : ℂ} {x : H n} (ht : t ≠ 0) (hx : (t,x) ∈ K) : G x ≤ G p.2 := by
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ),G x + e * barrier t ≤ G p.2 + e := by
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨⟨z,y⟩,hy,h'⟩ := Hk.tilted_peak hu hi hc hp he
    have ha : tilted G e (t,x) ≤ tilted G e (z,y) := h' hx
    rw [tilted_real _ _ _ ht,tilted_unit (z := z) _ _ _ hy.2,WithBot.coe_le_coe] at ha
    exact ha.trans (add_le_add_left (show G y ≤ G p.2 from hm hy) _)
  have ht₀ : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (ht₀.mul_const (barrier t))) (tendsto_const_nhds.add ht₀) h

end DiskFamily

end ANNS.ChapterIII.Plurisubharmonic.Maximum
