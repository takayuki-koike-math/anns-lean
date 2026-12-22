module

public import ANNSUedaBridge.CylinderTop

/-! # ANNS III.3.12. Absolutely convergent horizontal Fourier expansions with weights. -/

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


/-- A weighted bound on a vertical coefficient. -/
structure Row (W : ℝ → ℝ) (m : ℝ) (f : ℝ → ℂ) : Prop where
  nonneg : 0 ≤ m
  cont : Continuous f
  le : ∀ y, ‖f y‖ ≤ m * W y

/-- The indices may repeat a frequency. This avoids any rearrangement
of a conditionally convergent series when multiplying expansions. -/
def Waves (A : ℝ) (W : ℝ → ℝ) (M : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ (ι : Type) (n : ι → ℤ) (m : ι → ℝ) (f : ι → ℝ → ℂ),
    Summable m ∧ (∑' i, m i) ≤ M ∧ (∀ i, Row W (m i) (f i)) ∧
    ∀ z, HasSum (fun i => mode (freq A (n i)) (f i) z) (F z)

abbrev Source (A : ℝ) (M : ℝ) (F : ℂ → ℂ) := Waves A envelope M F
abbrev BoundedWaves (A : ℝ) (M : ℝ) (F : ℂ → ℂ) := Waves A (fun _ => 1) M F

theorem Waves.nonneg (d : Waves A W M F) : 0 ≤ M := by
  obtain ⟨_,_,_,_,_,h,hf,_⟩ := d
  exact (tsum_nonneg fun i => (hf i).nonneg).trans h

theorem Waves.weaken (d : Waves A W M F) (h : M ≤ N) : Waves A W N F := by
  obtain ⟨ι,n,m,f,hs,hb,hr,he⟩ := d
  exact ⟨ι,n,m,f,hs,hb.trans h,hr,he⟩

theorem Waves.bound (d : Waves A W M F) (hw : ∀ y, W y ≤ 1) (z : ℂ) : ‖F z‖ ≤ M := by
  obtain ⟨ι,n,m,f,hs,hb,hr,he⟩ := d
  rw [← (he z).tsum_eq]
  have hn := (he z).summable.norm
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum (fun i => ?_) hs).trans hb)
  rw [mode_norm]
  exact ((hr i).le z.im).trans (mul_le_of_le_one_right (hr i).nonneg (hw _))

theorem Waves.unweight (d : Waves A W M F) (hw : ∀ y, W y ≤ 1) : BoundedWaves A M F := by
  obtain ⟨ι,n,m,f,hs,hb,hr,he⟩ := d
  exact ⟨ι,n,m,f,hs,hb,fun i => ⟨(hr i).nonneg,(hr i).cont,fun y =>
    ((hr i).le y).trans (mul_le_mul_of_nonneg_left (hw y) (hr i).nonneg)⟩,he⟩

theorem mode_continuous (hf : Continuous f) (k : ℝ) : Continuous (mode k f) :=
  ((continuous_iff_continuousAt.mpr fun x => (wave_deriv k x).continuousAt).comp
    Complex.continuous_re).mul (hf.comp Complex.continuous_im)

theorem Waves.cont (d : Waves A W M F) (hw : ∀ y, W y ≤ 1) : Continuous F := by
  obtain ⟨ι,n,m,f,hs,_,hr,he⟩ := d
  rw [show F = fun z => ∑' i, mode (freq A (n i)) (f i) z from
    funext fun z => (he z).tsum_eq.symm]
  refine continuous_tsum (fun i => mode_continuous (hr i).cont _) hs ?_
  intro i z
  rw [mode_norm]
  exact ((hr i).le z.im).trans (mul_le_of_le_one_right (hr i).nonneg (hw _))

end Renormalization
end
end ANNS.ChapterIII.Dynamics
