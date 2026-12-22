module

public import ANNSUedaBridge.HermanOptimalRational

/-! # ANNS III.3.11. Local and global assertions of Remark III.3.11, beside (255). -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Herman CircleKAM
variable {θ r ε : ℝ}
/-- Global rigidity is the Herman condition. Local rigidity for irrational
angles is the Brjuno condition. Both comparisons are strict at every width. -/
theorem remark_3_11_optimal (p : 0 < r) :
    (∀ θ, GloballyLinearizable θ ↔ IsHerman θ) ∧
    (∀ θ, Irrational θ → (LocalOnStrip θ r ↔ IsBrjuno θ)) ∧
    {θ : ℝ | ANNS.ChapterI.Diophantine θ} ⊂ {θ | GloballyLinearizable θ} ∧
    {θ : ℝ | GloballyLinearizable θ} ⊂ {θ | Irrational θ ∧ LocalOnStrip θ r} := by
  refine ⟨remark_3_11_global_class,fun _ h => remark_3_11_local_iff h p,?_⟩
  have e : {θ | GloballyLinearizable θ} = {θ | IsHerman θ} :=
    Set.ext fun θ => remark_3_11_global_class θ
  have j : {θ | Irrational θ ∧ LocalOnStrip θ r} = {θ | Irrational θ ∧ IsBrjuno θ} := by
    ext θ
    exact and_congr_right fun h => remark_3_11_local_iff h p
  rw [e,j]
  exact remark_3_11_arithmetic

end
end ANNS.ChapterIII.Dynamics
