module

public import ANNS.ChapterI.EllipticTestBounds
public import ANNS.ChapterI.EllipticDifferenceL2

/-! # Families of tests with uniformly controlled jets

Boundedness is used through the equivalent null-sequence criterion. This makes localization and commutator estimates available without new differential calculus.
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

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

variable {K U : Set (Chart n)} {F G : ℕ → Chart n → ℂ} {k l : ℕ}

def scaled (σ : ℕ → ℂ) (F : ℕ → Chart n → ℂ) (t : ℕ) (y : Chart n) := σ t * F t y

structure TestFamily (k : ℕ) (F : ℕ → Chart n → ℂ) : Prop where
  smooth : ∀ t,ContDiff ℝ ∞ (F t)
  bounds : ∀ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) → NullJets univ univ k (scaled σ F)

theorem diff_scale (w : List (Fin n)) (d : ℂ) {f : Chart n → ℂ} (hf : ContDiff ℝ ∞ f) :
    diff w (fun x ↦ d * f x) = fun x ↦ d * diff w f x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [diff_cons,ih]
    funext x
    change fderiv ℝ (d • diff w f) x _ = _
    rw [fderiv_const_smul ((diff_smooth_global w hf).differentiable (by simp) x)]
    rfl

theorem TestFamily.of_L2 (hf : ∀ t,ContDiff ℝ ∞ (F t))
    (h : ∀ w : List (Fin n),w.length ≤ k → ∃ u : ℕ → L2Chart n,
      (∀ t,u t =ᵐ[volume] diff w (F t)) ∧ ∃ C : ℝ,∀ t, ‖u t‖ ≤ C) : TestFamily k F where
  smooth := hf
  bounds σ hs := by
    refine ⟨fun t ↦ (contDiff_const.mul (hf t)).contDiffOn,?_⟩
    intro w hw
    obtain ⟨u,hu,C,hC⟩ := h w hw
    apply Vanishes.of_ae (fun t ↦ σ t • u t)
    · simp only [norm_smul]
      apply squeeze_zero (fun t ↦ by positivity)
        (fun t ↦ mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))
      simpa using hs.norm.mul_const C
    · intro t
      unfold scaled
      rw [diff_scale _ _ (hf t)]
      filter_upwards [hu t,Lp.coeFn_smul (σ t) (u t)] with y hy hz
      rw [hz,Pi.smul_apply,hy,smul_eq_mul]

theorem TestFamily.jet (h : TestFamily k F) (w : List (Fin n)) (hw : l+w.length ≤ k) :
    TestFamily l (fun t ↦ diff w (F t)) where
  smooth t := diff_smooth_global _ (h.smooth t)
  bounds σ hs := by
    have hd := (h.bounds σ hs).derivative isOpen_univ w hw
    exact hd.congr isOpen_univ Subset.rfl fun t _ _ ↦
      congrFun (diff_scale w (σ t) (h.smooth t)) _

theorem physical_family {g : ℕ → FrequencyTest n}
    (h : ∀ w : List (Fin n),w.length ≤ k → ∃ C : ℝ,∀ t,‖physicalJet w (g t)‖ ≤ C) :
    TestFamily k (fun t ↦ physical (g t)) := by
  exact TestFamily.of_L2 (fun _ ↦ physical_smooth _) (fun w hw ↦
    ⟨fun t ↦ physicalJet w (g t),fun t ↦ physicalJet_ae _ _,h w hw⟩)

end ANNS.EllipticLocal
