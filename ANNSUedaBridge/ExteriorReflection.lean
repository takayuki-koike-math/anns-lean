module

public import ANNSUedaBridge.ExteriorAnnularData

/-! # ANNS III.3.11. Reflection by the unit circle is holomorphic on either side and at the rim. -/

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
namespace CircleKAM
open Complex ANNS.AnnularCauchy
open scoped ComplexConjugate
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

def reflectPoint (z : ℂ) := conj (z⁻¹)

theorem reflectPoint_norm (z : ℂ) : ‖reflectPoint z‖ = ‖z‖⁻¹ := by
  rw [reflectPoint,norm_conj,norm_inv]

theorem reflectPoint_twice (z : ℂ) : reflectPoint (reflectPoint z) = z := by
  simp [reflectPoint]

theorem reflectPoint_injective : Injective reflectPoint :=
  (show Involutive reflectPoint from reflectPoint_twice).injective

theorem reflectPoint_circle (z : Circle) : reflectPoint z = z := by
  rw [reflectPoint,← Circle.coe_inv,Circle.coe_inv_eq_conj,starRingEnd_self_apply]

theorem mirror_point (G : ℂ → ℂ) (z : ℂ) :
    Reflection.mirror G z = reflectPoint (G (reflectPoint z)) := by
  simp [Reflection.mirror,reflectPoint]

theorem mirror_analytic (a : AnalyticAt ℂ G (reflectPoint z))
    (hz : z ≠ 0) (v : G (reflectPoint z) ≠ 0) : AnalyticAt ℂ (Reflection.mirror G) z := by
  let f := fun w => conj (G (conj w))
  have b : AnalyticAt ℂ f z⁻¹ := by
    have j : ∀ᶠ w in 𝓝 z⁻¹, DifferentiableAt ℂ f w := by
      have e : Tendsto (fun w : ℂ => conj w) (𝓝 z⁻¹) (𝓝 (reflectPoint z)) :=
        continuous_star.continuousAt.tendsto
      filter_upwards [e.eventually a.eventually_analyticAt] with w hw
      exact differentiableAt_conj_conj_iff.mpr hw.differentiableAt
    apply DifferentiableOn.analyticAt (s:={w | DifferentiableAt ℂ f w})
      (fun _ h => h.differentiableWithinAt) j
  have t : f z⁻¹ ≠ 0 := by
    change conj (G (reflectPoint z)) ≠ 0
    simpa using v
  exact (b.comp (f:=fun w => w⁻¹) (analyticAt_id.inv hz)).inv t

theorem mirror_extends (a : Collar.Extends g G) :
    Collar.Extends g (Reflection.mirror G) := by
  have v (z : Circle) : G (reflectPoint z) = g z := by rw [reflectPoint_circle,a.agrees]
  refine ⟨fun z => mirror_analytic (by rw [reflectPoint_circle];exact a.hol z)
    (Circle.coe_ne_zero z) (by rw [v];exact Circle.coe_ne_zero _),?_⟩
  intro z
  rw [mirror_point,v,reflectPoint_circle]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
