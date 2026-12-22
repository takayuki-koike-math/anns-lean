module

public import ANNSUedaBridge.CollarConjugate

/-! # ANNS III.3.12. Changing the sign without losing any radius. -/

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
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


open scoped ComplexConjugate

theorem InverseChart.reflect (h : InverseChart μ r (Welding.flip F) H) (hr : 0 < r) :
    InverseChart (conj μ) r F (Welding.flip H) := by
  refine ⟨fun z hz => flip_reg (h.reg _ (by simpa using hz)),by simp [Welding.flip,h.zero],
    ?_,fun z hz => ?_,?_⟩
  · rw [flip_first (h.reg _ (mem_ball_self hr)),h.first,map_one]
  · by_cases he : z = 0
    · subst z
      rw [dslope_same,flip_first (h.reg _ (mem_ball_self hr)),h.first,map_one,sub_self,norm_zero]
      norm_num
    have he' : conj z ≠ 0 := by simpa
    have e : dslope (Welding.flip H) 0 z-1 = conj (dslope H 0 (conj z)-1) := by
      rw [dslope_of_ne _ he,dslope_of_ne _ he']
      simp [slope_def_field,Welding.flip]
    rw [e,norm_conj]
    exact h.close _ (by simpa)
  have t : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_conj.tendsto (0:ℂ))
  filter_upwards [t.eventually h.functional] with w hw
  simpa [Welding.flip] using congrArg (starRingEnd ℂ) hw

theorem Good.reflect (d : Good μ r) : Good (conj μ) r := by
  refine ⟨d.pos,d.small,fun G h => ?_⟩
  have e := flip_germ h
  rw [conj_conj] at e
  obtain ⟨H,t⟩ := d.chart _ e
  exact ⟨_,t.reflect d.pos⟩

theorem rot_neg (θ : ℝ) : rot (-θ : ℝ) = conj (rot θ) := by
  rw [← spiral_real,← spiral_real,spiral_exp,spiral_exp,← exp_conj,scale]
  simp [map_ofNat]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
