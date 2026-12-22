module

public import ANNSUedaBridge.TransferMonomial

/-! # ANNS III.3.12. Geometric sums bounded by Cauchy estimates in the perturbation parameter. -/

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
namespace Transfer
variable {r s R K δ : ℝ} {a b c z w μ ζ : ℂ} {f g : ℂ → ℂ} {m n q : ℕ}


theorem variation_bound (hu : ‖μ‖ = 1)
    (h : ∀ f, BoundedGerm μ f → Confined f r (1/4)) (hq : 0 < q)
    (hz : z ∈ ball 0 r) (m : ℕ) :
    ‖∑ i ∈ Finset.range m, (μ^q)^i‖ * ‖z‖^(q+1) ≤ 1/4 := by
  have t : ∀ c ∈ sphere (0 : ℂ) 1, ‖(twist μ q c)^[m] z‖ ≤ 1/4 :=
    fun c hc => (mem_ball_zero_iff.mp
      (h _ (twist_bounded hu hq (mem_sphere_zero_iff_norm.mp hc).le) m hz)).le
  have u := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    (twist_entire μ q m z).differentiableOn.diffContOnCl t
  rwa [(twist_variation μ q m z).deriv,norm_mul,norm_mul,norm_pow,norm_pow,
    hu,one_pow,one_mul,div_one] at u

end Transfer
end
end ANNS.ChapterIII.Dynamics
