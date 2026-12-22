module

public import ANNSUedaBridge.CylinderResponse

/-! # ANNS III.3.12. A bounded right inverse for ∂̄ on the cylinder. -/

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
variable {W V : ℝ → ℝ} {ι : Type*} {P Q : ι → ℂ → ℂ}


theorem mode_response (hA : 0 < A) (n : ℤ) (d : Decays f M) :
    Response A M (mode (freq A n) f) (mode (freq A n) (partner (freq A n) f))
      (mode (freq A n) (correction (freq A n) f)) := by
  refine ⟨fun z => ?_,fun z => ?_,fun z => ?_,
    mode_continuous d.cont _,mode_continuous (partner_cont d _) _,mode_period hA n _,
    correction_deriv d _,correction_limit d _⟩
  · rw [mode_norm]; exact d.sup _
  · rw [mode_norm]; exact partner_bound d _ _
  · rw [mode_norm]; exact correction_bound d _ _

theorem source_inverse (hA : 0 < A) (d : Source A M F) :
    ∃ G H : ℂ → ℂ, BoundedWaves A (3*M) G ∧ Response A M F G H := by
  obtain ⟨ι,n,m,f,hs,hb,hr,he⟩ := d
  have hf (i) : Decays (f i) (m i) := ⟨(hr i).nonneg,(hr i).cont,(hr i).le⟩
  have h := Response.sum hs (fun i => mode_response hA (n i) (hf i))
  rw [show (fun z => ∑' i, mode (freq A (n i)) (f i) z) = F from
    funext fun z => (he z).tsum_eq] at h
  refine ⟨_,_,?_,h.mono hb⟩
  refine ⟨ι,n,fun i => 3*m i,fun i => partner (freq A (n i)) (f i),
    hs.mul_left 3,?_,?_,?_⟩
  · rw [tsum_mul_left]; gcongr
  · exact fun i => ⟨mul_nonneg (by norm_num) (hf i).nonneg,partner_cont (hf i) _,fun y =>
      by rw [mul_one]; exact partner_bound (hf i) _ _⟩
  intro z
  exact (Summable.of_norm_bounded (hs.mul_left 3) (fun i =>
    (mode_response hA (n i) (hf i)).out_bound z)).hasSum

end Renormalization
end
end ANNS.ChapterIII.Dynamics
