module

public import ANNSUeda.ChapterV.DiscPole

/-! # ANNS V.4.4–5. A disc leaving a possibly singular support at any prescribed point. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


namespace DiscWeights
open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X]
  {U V : Set X} {f g : X → WithBot ℝ} {x : X}
local notation "Iₑ" => 𝓘(ℂ,E)

variable {J : Type} {D : Divisor E Z J}
  {φ : J → X → WithBot ℝ}

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem leaving (i : J) (hx : x ∈ D.patch i) :
    ∃ d : ℂ → X,d 0 = x ∧ d 1 ∉ Z ∧ MapsTo d (ball 0 2) (D.patch i) ∧
      ContMDiffOn 𝓘(ℂ) Iₑ ∞ d (ball 0 2) := by
  let e := chartAt E x
  have hx' : x ∈ e.source := mem_chart_source _ _
  have hn : e.target ∩ e.symm ⁻¹' D.patch i ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx'))
      ((e.continuousAt_symm (e.map_source hx')).preimage_mem_nhds
        ((D.op i).mem_nhds (by rwa [e.left_inv hx'])))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  have hy : ∃ y ∈ e.source ∩ e ⁻¹' ball (e x) (r/2), y ∉ Z := by
    by_contra! h
    have h' : Z ∈ 𝓝 x := mem_of_superset
      (inter_mem (e.open_source.mem_nhds hx') ((e.continuousAt hx').preimage_mem_nhds
        (ball_mem_nhds (e x) (half_pos hr)))) (fun y hy => h y hy)
    have hh := mem_interior_iff_mem_nhds.mpr h'
    rw [D.thin] at hh
    exact hh
  obtain ⟨y,⟨hy,hy'⟩,hz⟩ := hy
  have hw : ‖e y - e x‖ < r/2 := by rwa [← dist_eq_norm]
  let l := fun z : ℂ => e x + z • (e y - e x)
  have hl : ContDiff ℂ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hmem : MapsTo l (ball 0 2) (e.target ∩ e.symm ⁻¹' D.patch i) := by
    intro z h
    have h2 : ‖z‖ < 2 := by simpa [mem_ball] using h
    apply hs
    rw [mem_ball,dist_eq_norm,show l z - e x = z • (e y - e x) by simp [l],norm_smul]
    nlinarith [mul_le_mul_of_nonneg_right h2.le (norm_nonneg (e y - e x))]
  refine ⟨e.symm ∘ l,?_,?_,fun _ h => (hmem h).2,?_⟩
  · simp [l,e.left_inv hx']
  · simpa [l,e.left_inv hy] using hz
  exact contMDiffOn_chart_symm.comp hl.contMDiff.contMDiffOn (hmem.mono_right inter_subset_left)

end DiscWeights

end
end ANNS.ChapterV
