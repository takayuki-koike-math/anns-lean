module

public import ANNSUedaBridge.HermanOptimalLocal

/-! # ANNS III.3.11. Arbitrarily small perturbations admitting no analytic parametrization. -/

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
/-- Both the width of the strip and the accuracy are prescribed.
The failure applies even to a surjection from an arbitrary rigid rotation. -/
theorem remark_3_11_local_counterexample (h : Irrational θ) (b : ¬ IsBrjuno θ)
    (p : 0 < r) (e : 0 < ε) :
    ∃ (g : Circle ≃ₜ Circle) (pr : PreservesUnitOrientation g)
      (V : CircleDeg1Liftˣ) (F : ℂ → ℂ),
      Collar.RealAnalytic g pr ∧ unitRotationNumber pr = θ ∧
      Wide V F θ r ∧ (∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) ∧
      (∀ z ∈ band r, ‖F z - (z+θ)‖ < ε) ∧
      ∀ (μ : Circle) (ℓ : Circle → Circle), Surjective ℓ →
        (∀ z, g (ℓ z) = ℓ (μ*z)) → ¬ Welding.HolomorphicTrace ℓ := by
  obtain ⟨V,F,d,c,n,w,t,_⟩ := trace_witness
    (local_obstruction_iff_trace.mpr ((remark_3_11_no_trace_iff h).mpr b)) p e
  exact ⟨_,unitCircleHomeomorph_positive V,V,F,w,n,d,point_map V,c,t⟩

end
end ANNS.ChapterIII.Dynamics
