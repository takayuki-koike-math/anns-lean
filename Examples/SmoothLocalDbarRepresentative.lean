import ANNS.ChapterI.LocalDbarSmoothRegularity
import ANNS.ChapterI.LocalWeakDbarProduct

/-! A value changed on a null set need not be smooth. I.8.37 constructs the
correct smooth representative, whose value is forced by a.e. uniqueness. -/

noncomputable section
open Set Function Filter MeasureTheory Topology
open scoped ContDiff SchwartzMap
open ANNS ANNS.WeakWirtinger

private def spike (x : Space 1) : ℂ := if x=0 then 1 else 0

private theorem spike_ae_zero : spike =ᵐ[volume] 0 := by
  have h : ∀ᵐ x ∂(volume : Measure (Space 1)),x ≠ 0 := by simp [ae_iff]
  filter_upwards [h] with x hx
  simp only [spike,ite_eq_right hx,Pi.zero_apply]

example : ∃ v : Space 1 → ℂ,ContDiff ℝ ∞ v ∧ v=ᵐ[volume] spike ∧ v 0=0 ∧ spike 0=1 := by
  have hf : LocalLp.On spike 2 volume univ := LocalLp.on_zero.congr
    (by simpa only [Measure.restrict_univ] using spike_ae_zero.symm)
  have hw (j : Fin 1) : LocalWeakWirtinger.HasDbarOn univ spike 0 j := by
    have hz : LocalWeakWirtinger.HasDbarOn univ (0 : Space 1 → ℂ) 0 j := by
      intro φ _ _
      simp
    exact hz.congr MeasurableSet.univ
      (by simpa only [Measure.restrict_univ] using spike_ae_zero.symm) Filter.EventuallyEq.rfl
  obtain ⟨v,hvs,hve⟩ := LocalWeakWirtinger.theorem_I_8_37 isOpen_univ hf (fun _ ↦ 0)
    (fun _ ↦ contDiffOn_const) hw
  have hve' : v=ᵐ[volume] spike := by simpa only [Measure.restrict_univ] using hve
  have hv0 : EqOn v (0 : Space 1 → ℂ) univ := Measure.eqOn_open_of_ae_eq
    (by simpa only [Measure.restrict_univ] using hve'.trans spike_ae_zero)
    isOpen_univ hvs.continuousOn continuousOn_const
  exact ⟨v,contDiffOn_univ.mp hvs,hve',hv0 (mem_univ 0),by simp [spike]⟩
