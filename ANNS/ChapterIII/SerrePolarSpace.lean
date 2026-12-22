module

public import ANNS.ChapterIII.SerreBoundedLifts
public import ANNS.ChapterI.FrechetClosedGraph
public import ANNS.ChapterI.StrongDualTopology
public import ANNS.ChapterI.StrictLFOpenMapping

/-! # ANNS III.2.132. The Banach dual of a continuous seminorm. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5500
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E]

/-- A copy of E endowed only with the displayed seminorm. -/
def Gauged {E : Type} [AddCommGroup E] [Module ℂ E] (_p : Seminorm ℂ E) := E

variable (p : Seminorm ℂ E)

instance : SeminormedAddCommGroup (Gauged p) :=
  p.toAddGroupSeminorm.toSeminormedAddCommGroup

instance : NormedSpace ℂ (Gauged p) where
  toModule := inferInstanceAs (Module ℂ E)
  norm_smul_le c x := (map_smul_eq_mul p c (show E from x)).le

def gaugeId : E ≃ₗ[ℂ] Gauged p := LinearEquiv.refl ℂ E

theorem gaugeId_norm (x : E) : ‖gaugeId p x‖ = p x := rfl

/-- The Banach space of linear functionals bounded by a multiple of p. -/
abbrev Polar := StrongDual ℂ (Gauged p)

theorem norm_control (f : Polar p) (x : E) :
    ‖f (gaugeId p x)‖ ≤ ‖f‖ * p x := f.le_opNorm _

theorem norm_witness (x : E) :
    ∃ f : Polar p, ‖f‖ ≤ 1 ∧ ‖f (gaugeId p x)‖ = p x := by
  by_cases h : p x = 0
  · exact ⟨0,by simp,by simp [h]⟩
  obtain ⟨f,hf,he⟩ := exists_dual_vector ℂ (gaugeId p x) h
  refine ⟨f,hf.le,?_⟩
  rw [he,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),gaugeId_norm]

variable [TopologicalSpace E] [IsTopologicalAddGroup E]

theorem continuous_gaugeId (h : Continuous p) : Continuous (gaugeId p) := by
  apply continuous_of_continuousAt_zero (gaugeId p)
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  simpa only [gaugeId_norm,map_zero] using h.tendsto (0:E)

def gaugeMap (h : Continuous p) : E →L[ℂ] Gauged p :=
  ⟨(gaugeId p).toLinearMap,continuous_gaugeId p h⟩

def polarMap (h : Continuous p) : Polar p →L[ℂ] StrongDual ℂ E :=
  ContinuousLinearMap.precomp ℂ (gaugeMap p h)

theorem polarMap_apply (h : Continuous p) (f : Polar p) (x : E) :
    polarMap p h f x = f (gaugeId p x) := rfl

end ANNS.ChapterIII.SupportDuality

