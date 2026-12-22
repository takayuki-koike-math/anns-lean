module

public import ANNSUedaBridge.HermanOptimalSeparation
public import ANNSUedaBridge.RationalTurns

/-! # ANNS III.3.11. Rational rotation classes are excluded from global linearization. -/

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
theorem Herman.GloballyLinearizable.irrational (h : GloballyLinearizable θ) :
    Irrational θ := by
  rintro ⟨q,rfl⟩
  obtain ⟨g,p,t,b,_,_,w⟩ := remark_3_11_rational q
  obtain ⟨k,_,_,r⟩ := h g p b t
  apply w (point (q:ℝ)) k.symm k.symm.injective
  intro z
  obtain ⟨x,rfl⟩ := k.surjective z
  rw [r,k.symm_apply_apply,k.symm_apply_apply]

theorem remark_3_11_global_class (θ : ℝ) :
    GloballyLinearizable θ ↔ IsHerman θ :=
  ⟨fun h => (remark_3_11_global_iff h.irrational).mp h,
    fun h => (remark_3_11_global_iff h.1).mpr h⟩

theorem remark_3_11_global_class_trace (θ : ℝ) :
    (∀ (g : Circle ≃ₜ Circle) (o : PreservesUnitOrientation g),
      Collar.RealAnalytic g o → unitRotationNumber o = θ → HasTrace g) ↔ IsHerman θ :=
  global_trace_iff.symm.trans (remark_3_11_global_class θ)

end
end ANNS.ChapterIII.Dynamics
