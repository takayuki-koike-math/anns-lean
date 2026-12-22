module

public import ANNS.ChapterIII.UedaFrameSigns
public import ANNS.ChapterIII.AffineLeviTrace

/-! # ANNS V.4.6. The Wirtinger and real line tests coincide -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {s χ : E → ℝ} {t ε : ℝ}
open InnerProductSpace Plurisubharmonic Jet
open scoped Laplacian

theorem second_rc (hs : ContDiffAt ℝ 2 s x) (v w : E) :
    second (rc s) x v w = ((sndD s x v w : ℝ) : ℂ) :=
  sndD_linear_comp Complex.ofRealCLM hs v w

theorem line_trace (hs : ContDiffAt ℝ 2 s x) (v : E) :
    Δ (fun z : ℂ => s (x + z • v)) 0 / 4 = (levi (rc s) x v v).re := by
  have h : ContDiffAt ℝ 2 s (line x v 0) := by rwa [line_zero]
  change Δ (s ∘ line x v) 0 / 4 = _
  have hh : levi (rc s) x v v = ((Δ (s ∘ line x v) 0 / 4 : ℝ) : ℂ) := by
    rw [levi_diag (rc_smooth hs),second_rc hs,second_rc hs,lap_line h,line_zero]
    push_cast
    rfl
  rw [hh,Complex.ofReal_re]

variable {X : Type} [TopologicalSpace X]

def traceAt (e : OpenPartialHomeomorph X (ℂ × ℂ)) (φ : X → ℝ) (x : X) (v : ℂ × ℂ) : ℝ :=
  Δ (fun z : ℂ => φ (e.symm (e x + z • v))) 0 / 4

theorem trace_value (e : OpenPartialHomeomorph X (ℂ × ℂ)) (φ : X → ℝ) (x : X)
    (h : ContDiffAt ℝ ∞ (φ ∘ e.symm) (e x)) (v : ℂ × ℂ) :
    traceAt e φ x v = (levi (rc (φ ∘ e.symm)) (e x) v v).re :=
  line_trace (h.of_le (by simp)) v

end ANNS.ChapterIII.UedaLevi
