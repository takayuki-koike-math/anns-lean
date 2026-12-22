module

public import ANNSUedaBridge.HermanOptimalComparison
public import ANNSUedaBridge.HermanHierarchy

/-! # ANNS III.3.11. An explicit rotation class separating local and global linearization. -/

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
open Renormalization

/-- The first and subsequent partial quotients are specified by rapid.
Every germ and every sufficiently small circle perturbation linearizes.
An analytic circle diffeomorphism of the same class has no analytic
parametrization, even from a different rotation. -/
theorem remark_3_11_separation :
    ∃ θ ∈ Ioo (0:ℝ) 1, Irrational θ ∧ IsBrjuno θ ∧ ¬ IsHerman θ ∧
      (∀ n, (alpha θ n)⁻¹ = (rapid n:ℝ) + alpha θ (n+1)) ∧
      Quadratic.Linearizable θ ∧ (∀ r > 0, LocalOnStrip θ r) ∧
      ∃ (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g),
        Collar.RealAnalytic g p ∧ unitRotationNumber p = θ ∧
        ¬ HasTrace g ∧ ¬ AnalyticRotation g θ := by
  obtain ⟨θ,i,h,b,o,e⟩ := remark_3_11_brjuno_not_herman
  exact ⟨θ,i,h,b,o,e,(Quadratic.brjuno_yoccoz h).mpr b,
    fun _ p => (remark_3_11_local_iff h p).mpr b,remark_3_11_global_failure h o⟩

end
end ANNS.ChapterIII.Dynamics
