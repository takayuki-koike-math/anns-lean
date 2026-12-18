module

public import ANNS.ChapterIII.MonomialGradient

/-! # ANNS III.2.57. From a monomial chart to the differential downstairs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

variable {F : H n → ℂ} {a : H n} {π : H m → H n} {u : H m → ℂ}

theorem in_chart (hf : AnalyticAt ℂ F a) (hz : F a = 0) (hπ : AnalyticAt ℂ π 0)
    (ha : π 0 = a) (p : Fin m → ℕ) (hu : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0)
    (h : ∀ᶠ z in 𝓝 0, F (π z) = u z * Monomial.value p z) :
    Estimate (𝓝 0) (fun z ↦ ‖F (π z)‖) (fun z ↦ ‖fderiv ℂ F (π z)‖) := by
  subst a
  let K := ‖fderiv ℂ π 0‖ + 1
  have ht : 0 < K := by unfold K; positivity
  have hb : ∀ᶠ z in 𝓝 0, ‖fderiv ℂ π z‖ < K :=
    hπ.fderiv.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
  have he := Monomial.gradient p hu hn (hf.comp hπ) hz h
  apply he.transfer (a := id) tendsto_id (Eventually.of_forall fun _ ↦ rfl) ht
  filter_upwards [hπ.eventually_analyticAt,hπ.continuousAt.eventually hf.eventually_analyticAt,hb]
    with z hp hx hk
  change ‖fderiv ℂ (F ∘ π) z‖ ≤ _
  rw [fderiv_comp z hx.differentiableAt hp.differentiableAt, mul_comm K]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hk.le (norm_nonneg _))

variable {X : Type} [TopologicalSpace X]

def NormalChart (ρ : X → H n) (F : H n → ℂ) (x : X) : Prop :=
  ∃ (m : ℕ) (e : OpenPartialHomeomorph X (H m)), x ∈ e.source ∧ e x = 0 ∧
    AnalyticAt ℂ (ρ ∘ e.symm) 0 ∧
    ∃ (p : Fin m → ℕ) (u : H m → ℂ), AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, F (ρ (e.symm z)) = u z * Monomial.value p z

theorem projected {ρ : X → H n} {x : X} (hf : AnalyticAt ℂ F a) (hz : F a = 0)
    (ha : ρ x = a) (hc : NormalChart ρ F x) :
    Estimate (𝓝 x) (fun y ↦ ‖F (ρ y)‖) (fun y ↦ ‖fderiv ℂ F (ρ y)‖) := by
  obtain ⟨m,e,hx,he,hπ,p,u,hu,hn,h⟩ := hc
  have h₀ : (ρ ∘ e.symm) 0 = a := by rw [← he,Function.comp_apply,e.left_inv hx,ha]
  obtain ⟨θ,hθ,C,hc,hb⟩ := in_chart hf hz hπ h₀ p hu hn h
  refine ⟨θ,hθ,C,hc,?_⟩
  have ht : Tendsto e (𝓝 x) (𝓝 0) := he ▸ e.continuousAt hx
  filter_upwards [ht.eventually hb,e.open_source.mem_nhds hx] with y hy hy'
  simpa only [Function.comp_apply,e.left_inv hy'] using hy

end ANNS.ChapterIII.Gradient
