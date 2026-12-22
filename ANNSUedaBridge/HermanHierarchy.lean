module

public import ANNSUedaBridge.HermanSlow

/-! # ANNS III.3.11. Strict inclusions between Diophantine, Herman, and Brjuno classes. -/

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

open ANNS.ChapterI Herman Renormalization

/-- An explicit itinerary for the strictness of the first inclusion. -/
theorem remark_3_11_herman_not_diophantine :
    ∃ θ ∈ Ioo (0:ℝ) 1, IsHerman θ ∧ ¬ Diophantine θ ∧
      (∀ n, (alpha θ n)⁻¹ = (squareEntries n:ℝ) + alpha θ (n+1)) := by
  obtain ⟨θ,e⟩ := realize square_pos
  exact ⟨θ,e.unit,e.sq_herman,e.sq_not_diophantine,e.eq⟩

theorem diophantine_ssubset_herman :
    {θ : ℝ | Diophantine θ} ⊂ {θ : ℝ | IsHerman θ} := by
  refine ⟨fun _ => isHerman_of_diophantine,?_⟩
  obtain ⟨θ,_,h,p,_⟩ := remark_3_11_herman_not_diophantine
  exact fun s => p (@s θ h)

/-- The arithmetic hierarchy relevant to III.3.11. -/
theorem remark_3_11_arithmetic :
    {θ : ℝ | Diophantine θ} ⊂ {θ : ℝ | IsHerman θ} ∧
    {θ : ℝ | IsHerman θ} ⊂ {θ : ℝ | Irrational θ ∧ IsBrjuno θ} :=
  ⟨diophantine_ssubset_herman,herman_ssubset_brjuno⟩

end
end ANNS.ChapterIII.Dynamics
