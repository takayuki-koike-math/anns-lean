module

public import ANNS.ChapterI.EllipticDifferenceJets
public import ANNS.ChapterI.EllipticMovingErrors

/-! # Uniform bounds for the difference quotients of smooth coefficients

The mean-value estimate is along the coordinate segment only. No uniform
control away from the compact subsets under consideration is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

variable {n : ℕ} {K L U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}

def RegularFactor (F : ℕ → Chart n → ℂ) : Prop :=
  ∀ (w : List (Fin n)) (K : Set (Chart n)), IsCompact K →
    ∃ C : ℝ, ∀ᶠ t in atTop, ∀ x ∈ K, ‖quotients w F t x‖ ≤ C

theorem RegularFactor.step (h : RegularFactor F) (i : Fin n) : RegularFactor (delta i F) := by
  intro w K hK
  simpa only [quotients_append,quotients] using h (w++[i]) K hK

theorem difference_segment (i : Fin n) (t : ℕ) (x : Chart n)
    (hf : ContDiff ℝ ∞ (F t)) {C : ℝ}
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖diff [i] (F t) (s • stepVector i t+x)‖ ≤ C) :
    ‖delta i F t x‖ ≤ C := by
  let p := fun s : ℝ ↦ s • stepVector i t + x
  let g := fun s : ℝ ↦ F t (p s)
  have hg (s : ℝ) : HasDerivAt g (stepSize t • diff [i] (F t) (p s)) s := by
    have hd := ((hf.differentiable (by simp)) (p s)).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id' s).smul_const (stepVector i t)).add_const x)
    rw [one_smul,stepVector,map_smul] at hd
    exact hd
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hg s).differentiableAt) (C := stepSize t * C) (fun s hs ↦ by
      rw [(hg s).deriv,norm_smul,Real.norm_of_nonneg (stepSize_pos t).le]
      exact mul_le_mul_of_nonneg_left (hb s hs) (stepSize_pos t).le)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [g,p,one_smul,zero_smul,zero_add,sub_zero,norm_one,mul_one] at he
  rw [delta,moves,norm_mul,norm_inv,Complex.norm_of_nonneg (stepSize_pos t).le]
  exact (inv_mul_le_iff₀ (stepSize_pos t)).mpr he

theorem regularFactor_of_smooth {f : Chart n → ℂ} (hf : ContDiff ℝ ∞ f) :
    RegularFactor (fun _ ↦ f) := by
  intro w
  induction w generalizing f with
  | nil =>
    intro K hK
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    exact ⟨C,Eventually.of_forall fun _ ↦ hC⟩
  | cons i w ih =>
    intro K hK
    obtain ⟨L,hL,_,_,he⟩ := moving_carrier isOpen_univ (subset_univ _) hK i
    obtain ⟨C,hC⟩ := ih (diff_smooth_global [i] hf) L hL
    have hd := derivative_quotients (F := fun _ ↦ f) i w (fun _ ↦ hf)
    rw [← hd] at hC
    refine ⟨C,?_⟩
    filter_upwards [he,hC] with t ht hc x hx
    exact difference_segment i t x (quotients_smooth (F := fun _ ↦ f) (fun _ ↦ hf) w t)
      (fun s hs ↦ hc _ (ht x hx s hs))

theorem LocallyNull.mul_factor (hf : LocallyNull U F) (hg : RegularFactor G) :
    LocallyNull U (fun t x ↦ G t x * F t x) := by
  intro K hs hK
  obtain ⟨_,hh⟩ := hg [] K hK
  exact (hf K hs hK).mul_family hh

end ANNS.EllipticLocal
