module

public import ANNS.ChapterIII.PshAnalyticPull
public import ANNS.ChapterIII.KernelMonotone

/-! # ANNS III.2.83. Holomorphic pullback with arbitrary differential, including minus-infinity components. -/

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

open ComplexTangent Mollifier
variable {m : ℕ} {Ω : Set (H n)} {W : Set (H m)} {u : H n → WithBot ℝ} {F : H m → H n}

theorem proposition_2_83 (hu : Psh Ω u) (ho : IsOpen Ω) (hw : IsOpen W)
    (hf : AnalyticOnNhd ℂ F W) (hm : MapsTo F W Ω) : Psh W (u ∘ F) := by
  apply locality
  intro x hx
  obtain ⟨D,hd,hx',_,G,hc,hp,ha,he⟩ := decreasing_approximation hu ho (hm hx)
  have hv : IsOpen (W ∩ F ⁻¹' D) :=
    hf.continuousOn.isOpen_inter_preimage hw hd
  have hm' : MapsTo F (W ∩ F ⁻¹' D) D := fun _ hy ↦ hy.2
  refine ⟨_,hv,⟨hx,hx'⟩,?_⟩
  exact (decreasing_pull hd hv (fun j ↦ (hc j).of_le (by simp)) hp ha
    (fun y hy ↦ hf y hy.1) hm').congr hv (fun _ hy ↦ he (hm' hy))

end ANNS.ChapterIII.Plurisubharmonic
