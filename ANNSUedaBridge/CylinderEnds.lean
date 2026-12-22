module

public import ANNSUedaBridge.CylinderCollar

/-! # ANNS III.3.12. Limits at the fixed end of the cylinder. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open scoped ContDiff
open Complex


variable {P : ℂ ≃ₜ ℂ}

theorem Straightens.back (d : Straightens A M F G P) (z : ℂ) :
    ‖P.symm z - z‖ ≤ 8*M := by
  simpa only [P.apply_symm_apply,norm_sub_rev (P.symm z) z] using d.near (P.symm z)

theorem Straightens.back_shift (d : Straightens A M F G P) (z : ℂ) :
    P.symm (z+A) = P.symm z + A := by
  apply P.injective
  rw [P.apply_symm_apply,d.shift,P.apply_symm_apply]

theorem top_of_near {ι : Type*} {l : Filter ι} {U V : ι → ℂ}
    (h : Tendsto U l topEnd) (e : ∀ᶠ i in l, ‖V i-U i‖ ≤ M) : Tendsto V l topEnd := by
  rw [topEnd,tendsto_comap_iff] at *
  apply tendsto_atTop_mono' l _ ((tendsto_atTop_add_const_right _ (-M)) h)
  filter_upwards [e] with i hi
  have b := (abs_le.mp ((abs_im_le_norm _).trans hi)).1
  simp only [comp_apply,sub_im] at *
  linarith

theorem Straightens.inverse_limit (d : Straightens A M F G P) :
    ∃ c : ℂ, Tendsto (fun z => P.symm z-z) topEnd (𝓝 c) := by
  have h : Tendsto P.symm topEnd topEnd :=
    top_of_near tendsto_id (Eventually.of_forall d.back)
  obtain ⟨c,hc⟩ := d.limit
  exact ⟨-c,by simpa only [comp_def,neg_sub,P.apply_symm_apply] using (hc.comp h).neg⟩

theorem decay_limit (M : ℝ) :
    Tendsto (fun z : ℂ => M * Real.exp (-z.im)) topEnd (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := M)).mul
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp im_limit))

theorem interpolate_limit (d : Decay N 0 H) (p : Straightens A M F G P) :
    ∃ c : ℂ, Tendsto (fun z => interpolate A H (P.symm z) - z) topEnd (𝓝 c) := by
  have h : Tendsto P.symm topEnd topEnd :=
    top_of_near tendsto_id (Eventually.of_forall p.back)
  have ht : Tendsto (fun z => interpolate A H z-z) topEnd (𝓝 0) :=
    squeeze_zero_norm (interpolate_small d) (decay_limit N)
  obtain ⟨c,hc⟩ := p.inverse_limit
  exact ⟨c,by simpa only [comp_def,sub_add_sub_cancel,zero_add] using (ht.comp h).add hc⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
