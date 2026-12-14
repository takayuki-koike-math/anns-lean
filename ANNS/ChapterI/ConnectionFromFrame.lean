module

public import ANNS.ChapterI.DualConnectionGauge

/-! # I.8.22. A local parallel connection transported into a second frame -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Function Filter Topology
open scoped ContDiff

namespace ANNS.ConnectionForms

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

local instance instTransportLocalEndGroup : NormedAddCommGroup (F →L[ℂ] F) := inferInstance
local instance instTransportLocalEndReal : NormedSpace ℝ (F →L[ℂ] F) := inferInstance
local instance instTransportLocalEndComplex : NormedSpace ℂ (F →L[ℂ] F) := inferInstance
/-- For a frame G with inverse R the pulled back zero connection has
matrix G dR in the receiving coordinates. -/
def fromFrame (G R : E → F →L[ℂ] F) (x : E) : OneForm E F :=
  (realComposition F (G x)).comp (fderiv ℝ R x)

theorem fromFrame_smooth (G R : E → F →L[ℂ] F) {x : E}
    (hg : ContDiffAt ℝ ∞ G x) (hr : ContDiffAt ℝ ∞ R x) :
    ContDiffAt ℝ ∞ (fromFrame E F G R) x := by
  have h1 := (realComposition F).contDiff.contDiffAt.comp x hg
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ R) x := hr.fderiv_right (by simp)
  exact h1.clm_comp h2

theorem fromFrame_gauge (G R H S g : E → F →L[ℂ] F) (e : E → E) {x : E}
    (hr : DifferentiableAt ℝ R x) (hs : DifferentiableAt ℝ S (e x))
    (hg : DifferentiableAt ℝ g x) (he : DifferentiableAt ℝ e x)
    (hc : (fun y ↦ (R y).comp (g y)) =ᶠ[𝓝 x] S ∘ e)
    (hi : (G x).comp (R x) = ContinuousLinearMap.id ℂ F)
    (hj : (g x).comp (H (e x)) = G x) (u : E) :
    fderiv ℝ g x u + (fromFrame E F G R x u).comp (g x) =
      (g x).comp (fromFrame E F H S (e x) (fderiv ℝ e x u)) := by
  apply ContinuousLinearMap.ext
  intro v
  have hd := (realComposition F).hasFDerivAt_of_bilinear hr.hasFDerivAt hg.hasFDerivAt
  have h := congrArg (fun L : E →L[ℝ] (F →L[ℂ] F) ↦ L u v) hd.fderiv
  change fderiv ℝ (fun y ↦ (R y).comp (g y)) x u v =
    R x (fderiv ℝ g x u v) + fderiv ℝ R x u (g x v) at h
  rw [hc.fderiv_eq,fderiv_comp x hs he] at h
  have h' := congrArg (G x) h
  have hi' : G x (R x (fderiv ℝ g x u v)) = fderiv ℝ g x u v :=
    DFunLike.congr_fun hi _
  rw [map_add,hi'] at h'
  change fderiv ℝ g x u v + G x (fderiv ℝ R x u (g x v)) =
    (g x).comp (H (e x)) (fderiv ℝ S (e x) (fderiv ℝ e x u) v)
  rw [hj]
  exact h'.symm

end ANNS.ConnectionForms
