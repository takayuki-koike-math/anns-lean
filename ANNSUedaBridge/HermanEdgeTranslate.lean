module

public import ANNSUedaBridge.HermanMirrorInverse

/-! # ANNS III.3.11. Translations of Fourier expansions in the vertical direction. -/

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
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
def vertical (d : ℝ) (F : ℂ → ℂ) (z : ℂ) := F (z+d*I)

theorem vertical_mode (d k : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    vertical d (mode k f) z = mode k (fun y => f (y+d)) z := by
  simp [mode,vertical]

theorem vertical_bounded (u : BoundedWaves A M F) (d : ℝ) :
    BoundedWaves A M (vertical d F) := by
  obtain ⟨ι,n,m,f,k,t,h,p⟩ := u
  refine ⟨ι,n,m,fun i y => f i (y+d),k,t,fun i => ?_,fun z => ?_⟩
  · exact ⟨(h i).nonneg,(h i).cont.comp (continuous_id.add continuous_const),
      fun y => (h i).le _⟩
  simp only [← vertical_mode]
  exact p _

theorem vertical_period (u : Periodic F (A:ℂ)) (d : ℝ) :
    Periodic (vertical d F) (A:ℂ) := by
  intro z
  rw [vertical,vertical,add_right_comm,u]

theorem vertical_top (d : ℝ) : Tendsto (fun z : ℂ => z+d*I) topEnd topEnd := by
  apply tendsto_comap_iff.mpr
  simpa [comp_def] using (tendsto_atTop_add_const_right topEnd d im_limit)
end Herman
end
end ANNS.ChapterIII.Dynamics
