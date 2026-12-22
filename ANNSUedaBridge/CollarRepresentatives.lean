module

public import ANNSUedaBridge.CollarDistance

/-! # ANNS III.3.12. Descent without choosing a branch cut in the base. -/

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


def representative (A : ℝ) (w : ℂ) : ℂ :=
  if h : 0 < A ∧ w ≠ 0 then (deck_lift h.1 h.2).choose else 0

theorem representative_spec (hA : 0 < A) (hw : w ≠ 0) :
    0 ≤ (representative A w).re ∧ (representative A w).re < A ∧
      deck A (representative A w) = w := by
  rw [representative,dite_eq_left ⟨hA,hw⟩]
  exact (deck_lift hA hw).choose_spec

theorem representative_top {ι : Type*} {l : Filter ι} {V : ι → ℂ} (hA : 0 < A)
    (h : Tendsto V l (𝓝 0)) (e : ∀ᶠ i in l, V i ≠ 0) :
    Tendsto (representative A ∘ V) l topEnd := by
  apply (deck_top hA).mp
  apply h.congr'
  filter_upwards [e] with i hi
  exact (representative_spec hA hi).2.2.symm

theorem deck_descent (hA : 1 ≤ A) (hl : -1/32 < v.re) (hr : v.re - A < 1/32)
    (ht : ∀ z : ℂ, |z.re| < 1/32 → z.im = v.im → (z = v ∨ z+A = v) → H (z+A) = H z) :
    H (representative A (deck A v)) = H v := by
  obtain ⟨h₁,h₂,h₃⟩ := representative_spec (zero_lt_one.trans_le hA) (deck_ne A v)
  rcases deck_translate hA h₃ (by linarith) (by linarith) hl hr with h|h|h
  · rw [h]
  · rw [h]
    rw [h,add_re,ofReal_re] at h₂
    exact ht v (abs_lt.mpr ⟨by linarith,by linarith⟩) rfl (.inl rfl)
  nth_rw 2 [h]
  have e := congrArg Complex.im h
  have t := congrArg Complex.re h
  simp only [add_re,add_im,ofReal_im,ofReal_re,add_zero] at e t
  exact (ht _ (abs_lt.mpr ⟨by linarith,by linarith⟩) e.symm (.inr h.symm)).symm

theorem strip_holomorphic (hA : 1 ≤ A) (hl : -1/32 < v.re) (hr : v.re - A < 1/32)
    (h : DifferentiableAt ℂ H v)
    (he : ∀ᶠ y in 𝓝 v.im, ∀ z : ℂ, |z.re| < 1/32 → z.im = y → H (z+A) = H z) :
    DifferentiableAt ℂ (H ∘ representative A) (deck A v) := by
  apply analytic_factor (zero_lt_one.trans_le hA) _ h
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hl),
    (continuous_re.sub continuous_const).continuousAt.eventually (gt_mem_nhds hr),
    continuous_im.continuousAt.eventually he] with w a b c
  exact deck_descent hA a b (fun z hx hz _ => c z hx hz)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
