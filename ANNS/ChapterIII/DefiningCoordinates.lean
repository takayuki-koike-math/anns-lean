module

public import ANNS.ChapterI.SubmersionCoordinates

/-! # ANNS III.1.12(i). Choose a local defining function as first coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 495000

namespace ANNS.ChapterIII.Defining

open Set Filter Function
open scoped Topology ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {ρ σ : E → ℝ} {x : E} {k : ℕ∞}

/-- Neighborhood regularity, also for k = ∞. -/
def Near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ∞)
    (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y

theorem submersion (h : fderiv ℝ ρ x ≠ 0) : Surjective (fderiv ℝ ρ x) := by
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ ρ x v ≠ 0 := by
    by_contra! hn
    exact h (ContinuousLinearMap.ext hn)
  intro t
  exact ⟨(t / fderiv ℝ ρ x v) • v,by rw [map_smul, smul_eq_mul,div_mul_cancel₀ _ hv]⟩

variable [CompleteSpace E]

theorem coordinates (hr : Near k ρ x) (hz : ρ x = 0) (h : fderiv ℝ ρ x ≠ 0)
    (hk : (k : ℕ∞ω) ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph E (ℝ × (fderiv ℝ ρ x).ker),
      x ∈ Φ.source ∧ Φ x = 0 ∧ (∀ y, (Φ y).1 = ρ y) ∧ Near k Φ x ∧ Near k Φ.symm 0 := by
  have hd := submersion h
  by_cases hi : (k : ℕ∞ω) = ∞
  · obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hr
    have hu : ContDiffOn ℝ ∞ ρ U := hi ▸ (show ContDiffOn ℝ k ρ U from
      fun y hy ↦ (hU hy).contDiffWithinAt)
    obtain ⟨Φ,hs,_,hp,hf,he,he'⟩ := ANNS.SubmersionCoordinates.exists_normalForm ho hu hx hd
    refine ⟨Φ,hs,hp,fun y ↦ by rw [hf,hz,sub_zero],?_,?_⟩
    · unfold Near
      rw [hi]
      filter_upwards [Φ.open_source.mem_nhds hs] with y hy using he.contDiffAt
        (Φ.open_source.mem_nhds hy)
    · unfold Near
      rw [hi]
      filter_upwards [Φ.open_target.mem_nhds (hp ▸ Φ.map_source hs)] with y hy using
        he'.contDiffAt (Φ.open_target.mem_nhds hy)
  · let T := fderiv ℝ ρ x
    have hker := T.ker_closedComplemented_of_finiteDimensional_range
    let P := Classical.choose hker
    have hrx : ContDiffAt ℝ k ρ x := Filter.Eventually.self_of_nhds hr
    let D : ImplicitFunctionData ℝ E ℝ T.ker := {
      leftFun := ρ
      leftDeriv := T
      rightFun := fun y ↦ P (y-x)
      rightDeriv := P
      pt := x
      hasStrictFDerivAt_leftFun := hrx.hasStrictFDerivAt_fderiv hk
      hasStrictFDerivAt_rightFun := P.comp_hasStrictFDerivAt ((hasStrictFDerivAt_id x).sub_const x)
      range_leftDeriv := LinearMap.range_eq_top.mpr hd
      range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec hker)
      isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec hker) }
    have hc : ContDiffAt ℝ k D.rightFun D.pt :=
      (P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    have he : D.prodFun D.pt = 0 := by
      rw [D.prodFun_apply]
      change (ρ x,P (x-x)) = 0
      simp [hz]
    have hi' := ImplicitFunctionData.contDiffAt_implicitFunction (φ := D) hrx hc hk
    have hi₁ : D.implicitFunction.uncurry = ⇑D.toOpenPartialHomeomorph.symm := by
      funext ⟨a,b⟩; exact D.implicitFunction_apply
    rw [he,hi₁] at hi'
    refine ⟨D.toOpenPartialHomeomorph,D.pt_mem_toOpenPartialHomeomorph_source,
      ?_,?_,?_,hi'.eventually hi⟩
    · rw [D.toOpenPartialHomeomorph_coe]; exact he
    · intro y; rw [D.toOpenPartialHomeomorph_apply]
    · rw [D.toOpenPartialHomeomorph_coe,show D.prodFun = fun y ↦ (D.leftFun y,D.rightFun y)
        from funext D.prodFun_apply]
      exact (hrx.prodMk hc).eventually hi

end ANNS.ChapterIII.Defining
