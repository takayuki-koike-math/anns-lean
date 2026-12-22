module

public import ANNSUedaBridge.Theorem46

/-! # ANNS V.4.6. Restriction to finite values on a punctured neighborhood. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open Surface
variable [T2Space X]

open ANNS.OneVariable Real Metric

private theorem upper_transfer {Y : Type} [TopologicalSpace Y]
    {U : Set Y} {f g : Y → WithBot ℝ} (hf : UpperSemicontinuousOn f U)
    (h : EqOn f g U) : UpperSemicontinuousOn g U := by
  intro x hx y hy
  filter_upwards [hf x hx y ((h hx).trans_lt hy),self_mem_nhdsWithin] with z hz hU
  exact (h hU).symm.trans_lt hz

omit [T2Space X] [IsManifold I₂ ∞ X] in
theorem PshOn.transfer {U : Set X} {f g : X → WithBot ℝ} (hf : PshOn U f)
    (h : EqOn f g U) : PshOn U g := by
  refine ⟨upper_transfer hf.upper h,?_⟩
  intro D ho φ hφ hm
  have he : EqOn (f ∘ φ) (g ∘ φ) D := fun _ hx => h (hm hx)
  have hd := hf.disc D ho φ hφ hm
  refine ⟨upper_transfer hd.upper he,?_⟩
  intro x hx
  filter_upwards [small_discs (ho.mem_nhds hx),hd.mean x hx] with r hr hmean
  intro b
  have hs : EqOn (clip b (f ∘ φ)) (clip b (g ∘ φ)) (sphere x |r|) := by
    rw [abs_of_pos hr.1]
    intro z hz
    simp only [clip,he (hr.2 (sphere_subset_closedBall hz))]
  rw [← he hx,← circleAverage_congr_sphere hs]
  exact hmean b

omit [T2Space X] [IsManifold I₂ ∞ X] in
theorem PshOn.real_germ {U : Set X} {f : X → WithBot ℝ} {u : X → ℝ}
    (ho : IsOpen U) (hz : Z ⊆ U) (hf : PshOn (U \ Z) f)
    (he : ∀ᶠ x in punctured Z,f x = (u x : WithBot ℝ)) : PshGerm Z u := by
  obtain ⟨W,hw,hzw,h⟩ := eventually_punctured.mp he
  refine ⟨W ∩ U,hw.inter ho,subset_inter hzw hz,?_⟩
  exact (hf.mono (sdiff_subset_sdiff_left (inter_subset_right (s := W)))).transfer
    (fun x hx => h x ⟨hx.1.1,hx.2⟩)

end
end ANNS.ChapterV
