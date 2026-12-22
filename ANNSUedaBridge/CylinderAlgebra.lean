module

public import ANNSUedaBridge.CylinderExpansion

/-! # ANNS III.3.12. Products and sums of the coefficient expansions. -/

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


theorem Waves.add (d : Waves A W M F) (e : Waves A W N G) : Waves A W (M+N) (F+G) := by
  obtain ⟨ι,n,m,f,hs,hb,hr,he⟩ := d
  obtain ⟨κ,l,p,g,ht,hc,hq,hg⟩ := e
  refine ⟨ι ⊕ κ,Sum.elim n l,Sum.elim m p,Sum.elim f g,.sum _ hs ht,?_,?_,?_⟩
  · rw [Summable.tsum_sum (f := Sum.elim m p) hs ht]
    exact add_le_add hb hc
  · rintro (i|j)
    · exact hr i
    · exact hq j
  · intro z
    exact HasSum.sum (he z) (hg z)

theorem Waves.neg (d : Waves A W M F) : Waves A W M (-F) := by
  obtain ⟨ι,n,m,f,hs,hb,hr,he⟩ := d
  refine ⟨ι,n,m,fun i => -f i,hs,hb,fun i => ⟨(hr i).nonneg,(hr i).cont.neg,
    fun y => by simpa using (hr i).le y⟩,?_⟩
  intro z
  simpa only [mode,Pi.neg_apply,mul_neg] using! (he z).neg

theorem Waves.mul (d : Waves A W M F) (e : BoundedWaves A N G) : Waves A W (M*N) (F*G) := by
  have hm := d.nonneg
  obtain ⟨ι,n,m,f,hs,hb,hr,he⟩ := d
  obtain ⟨κ,l,p,g,ht,hc,hq,hg⟩ := e
  have hu := hs.mul_of_nonneg ht (fun i => (hr i).nonneg) (fun j => (hq j).nonneg)
  refine ⟨ι × κ,fun ij => n ij.1 + l ij.2,fun ij => m ij.1 * p ij.2,
    fun ij => f ij.1 * g ij.2,hu,?_,?_,?_⟩
  · rw [← hs.tsum_mul_tsum ht hu]
    exact mul_le_mul hb hc (tsum_nonneg fun j => (hq j).nonneg) hm
  · rintro ⟨i,j⟩
    refine ⟨mul_nonneg (hr i).nonneg (hq j).nonneg,(hr i).cont.mul (hq j).cont,?_⟩
    intro y
    change ‖f i y * g j y‖ ≤ m i * p j * W y
    rw [norm_mul,mul_right_comm (m i)]
    exact mul_le_mul ((hr i).le _) (by simpa using (hq j).le y)
      (norm_nonneg _) ((norm_nonneg _).trans ((hr i).le _))
  · intro z
    simp only [mode_mul]
    exact (he z).mul (hg z) ((he z).summable.norm.mul_norm
      (hg z).summable.norm).of_norm

end Renormalization
end
end ANNS.ChapterIII.Dynamics
