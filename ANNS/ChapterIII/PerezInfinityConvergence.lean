module

public import ANNS.ChapterIII.PerezInfinityBound

/-! # ANNS III.3.23(i). Local uniform convergence of inverse maps at infinity -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

/-- In the reciprocal coordinates at source and target, local uniform
convergence on the punctured disk extends across zero by a common bound. -/
theorem inverse_chart_convergence
    {U : ℕ → Set ℂ} {V : Set ℂ} {h : ℕ → OpenPartialHomeomorph ℂ ℂ}
    {H : OpenPartialHomeomorph ℂ ℂ} {R : ℝ} (hr : 0 < R)
    (hh : ∀ i, ExteriorHolomorphic (U i) (h i))
    (hk : ∀ i, (0 : ℂ) ∈ U i) (hs : ∀ i, U i ⊆ ball 0 R)
    (hH : ExteriorHolomorphic V H) (h0 : (0 : ℂ) ∈ V) (hV : V ⊆ ball 0 R)
    (hc : TendstoLocallyUniformlyOn (fun i y => (h i).symm y) H.symm atTop H.target) :
    TendstoLocallyUniformlyOn (fun i => inverted (h i).symm) (inverted H.symm)
      atTop (ball (0 : ℂ) R⁻¹) := by
  let S := ball (0 : ℂ) R⁻¹ \ {0}
  have hm : MapsTo (fun z : ℂ => z⁻¹) S H.target :=
    fun _ hz => (inverse_chart_bound hH h0 hr hV hz.1).1 hz.2
  have hn : ∀ y ∈ H.target, H.symm y ≠ 0 := by
    intro y hy
    exact norm_pos_iff.mp (zero_lt_one.trans (hH.toExterior.source_iff.mp (H.map_target hy)))
  have ht : TendstoLocallyUniformlyOn (fun i => inverted (h i).symm) (inverted H.symm)
      atTop S := by
    have hv := (hc.inv₀ H.continuousOn_symm hn).comp (fun z : ℂ => z⁻¹) hm
      (continuousOn_id.inv₀ fun _ hz => hz.2)
    refine (hv.congr ?_).congr_right ?_
    · intro i z hz
      exact (ite_eq_right (show z ≠ 0 from hz.2)).symm
    · intro z hz
      exact (ite_eq_right (show z ≠ 0 from hz.2)).symm
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε t ht'
  by_cases nt : t = 0
  · subst t
    have hc' : ContinuousAt (fun z : ℂ => R * ‖z‖ + R * ‖z‖) 0 := by fun_prop
    have he : ∀ᶠ z : ℂ in 𝓝 0, R * ‖z‖ + R * ‖z‖ < ε :=
      hc'.eventually (gt_mem_nhds (by simpa using hε))
    refine ⟨_,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds he),?_⟩
    refine Eventually.of_forall fun i y hy => ?_
    exact (dist_le_norm_add_norm _ _).trans_lt
      ((add_le_add (inverse_chart_bound hH h0 hr hV hy.1).2
        (inverse_chart_bound (hh i) (hk i) hr (hs i) hy.1).2).trans_lt hy.2)
  have mem : t ∈ S := ⟨ht',nt⟩
  obtain ⟨D,hD,h⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp ht ε hε t mem
  have ho : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds mem)] at hD
  exact ⟨D,mem_nhdsWithin_of_mem_nhds hD,h⟩

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
