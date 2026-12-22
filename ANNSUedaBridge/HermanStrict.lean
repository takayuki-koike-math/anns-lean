module

public import ANNSUedaBridge.HermanRapid

/-! # ANNS III.3.11. Strict inclusion of the Herman class in the Brjuno class. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open Herman Renormalization


/-- The distinction in III.3.11 following (255), witnessed in (0,1).
The first entry is 2, and each subsequent entry is obtained from the
previous one by taking an exponential and rounding up. -/
theorem remark_3_11_brjuno_not_herman :
    ∃ θ ∈ Ioo (0:ℝ) 1, Irrational θ ∧ IsBrjuno θ ∧ ¬ IsHerman θ ∧
      (∀ n, (alpha θ n)⁻¹ = (rapid n:ℝ) + alpha θ (n+1)) := by
  obtain ⟨θ,e⟩ := realize rapid_pos
  exact ⟨θ,e.unit,e.irr,e.rapid_tempered.brjuno e.irr,e.rapid_not_herman,e.eq⟩

theorem herman_ssubset_brjuno :
    {θ : ℝ | IsHerman θ} ⊂ {θ : ℝ | Irrational θ ∧ IsBrjuno θ} := by
  refine ⟨fun θ h => ⟨h.1,h.2.1⟩,?_⟩
  obtain ⟨θ,_,h,b,p,_⟩ := remark_3_11_brjuno_not_herman
  exact fun s => p (@s θ ⟨h,b⟩)

end
end ANNS.ChapterIII.Dynamics
