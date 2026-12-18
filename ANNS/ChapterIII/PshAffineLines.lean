module

public import ANNS.ChapterI.SubmeanL1

/-! # ANNS III.2.80. Affine lines, full lower truncations, and the value −∞ on any component. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Set E} {f g : E → WithBot ℝ} {x a v : E} {z : ℂ} {r : ℝ} {n : ℕ}

def line (a v : E) (z : ℂ) : E := a + z • v

theorem line_zero (a v : E) : line a v 0 = a := by simp [line]

theorem line_add (a v : E) (z w : ℂ) : line a v (z+w) = line (line a v z) v w := by
  simp [line,add_smul,add_assoc]

theorem line_cont (a v : E) : Continuous (line a v) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem line_analytic (a v : E) (z : ℂ) : AnalyticAt ℂ (line a v) z :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

structure Psh (U : Set E) (f : E → WithBot ℝ) : Prop where
  upper : UpperSemicontinuousOn f U
  slice : ∀ a v : E, v ≠ 0 → SubharmonicOn (f ∘ line a v) (line a v ⁻¹' U)

theorem Psh.mono (hf : Psh U f) (h : V ⊆ U) : Psh V f :=
  ⟨hf.upper.mono h,fun a v hv ↦ (hf.slice a v hv).mono (preimage_mono h)⟩

theorem bottom (U : Set E) : Psh U (fun _ ↦ ⊥) :=
  ⟨fun _ _ _ ha ↦ Eventually.of_forall fun _ ↦ ha,fun _ _ _ ↦ bottom_subharmonic _⟩

def DiskMean (U : Set E) (f : E → WithBot ℝ) : Prop :=
  ∀ (a v : E), v ≠ 0 → ∀ r : ℝ, 0 < r → MapsTo (line a v) (closedBall 0 r) U →
    ∀ b : ℝ, f a ≤ (↑(circleAverage (clip b (f ∘ line a v)) 0 r : ℝ) : WithBot ℝ)

theorem Psh.disk (hf : Psh U f) : DiskMean U f := by
  intro a v hv r hr hs b
  have he : (f ∘ line a v) 0 = f a := by rw [Function.comp_apply,line_zero]
  exact he ▸ (le_clip b (f ∘ line a v) 0).trans
    (WithBot.coe_le_coe.mpr ((hf.slice a v hv).circle hr hs b))

theorem disk_iff (ho : IsOpen U) :
    Psh U f ↔ UpperSemicontinuousOn f U ∧ DiskMean U f := by
  refine ⟨fun hf ↦ ⟨hf.upper,hf.disk⟩,?_⟩
  rintro ⟨hu,hd⟩
  refine ⟨hu,fun a v hv ↦ ⟨hu.comp (line_cont a v).continuousOn (fun _ h ↦ h),?_⟩⟩
  intro z hz
  have hx : line a v z ∈ U := hz
  have h₀ : (0:ℂ) ∈ line (line a v z) v ⁻¹' U := by rwa [mem_preimage,line_zero]
  filter_upwards [small_discs ((ho.preimage (line_cont _ _)).mem_nhds h₀)] with r hr
  intro b
  have h := hd _ _ hv r hr.1 hr.2 b
  rw [← circleAverage_map_add_const]
  have he : (fun w ↦ clip b (f ∘ line a v) (w+z)) = clip b (f ∘ line (line a v z) v) := by
    funext w
    have hw : line a v (w+z) = line (line a v z) v w := by rw [add_comm,line_add]
    simp only [clip,Function.comp_apply,hw]
  rw [he]
  exact h

end ANNS.ChapterIII.Plurisubharmonic
