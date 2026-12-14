module

public import ANNS.ChapterI.EllipticDualMoves
public import ANNS.ChapterI.EllipticTestCutoff

/-! # Backward translates preserve the test estimates and stay inside the open set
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

theorem diff_backwards (w : List (Fin n)) (i : Fin n) (F : ℕ → Chart n → ℂ)
    (t : ℕ) : diff w (backwards i F t) =
    backwards i (fun s ↦ diff w (F s)) t := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [diff_cons,ih]
    funext y
    change fderiv ℝ (fun z ↦ diff w (F t) (-stepVector i t + z)) y _ = _
    rw [fderiv_comp_add_left]
    rfl

theorem Vanishes.backwards (hf : Vanishes univ F) (i : Fin n) :
    Vanishes univ (EllipticLocal.backwards i F) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨fun t ↦ shift volume (stepVector i t) (u t),?_,?_⟩
  · simpa only [shift_norm] using hu
  · filter_upwards [he] with t ht
    have h := (measurePreserving_add_left volume (-stepVector i t)).quasiMeasurePreserving
    filter_upwards [h.tendsto_ae.eventually ht,shift_ae volume (stepVector i t) (u t)] with x hx hz _
    rw [hz]
    exact hx (mem_univ _)

theorem TestFamily.backwards (hf : TestFamily k F) (i : Fin n) :
    TestFamily k (EllipticLocal.backwards i F) where
  smooth t := (hf.smooth t).comp (contDiff_const.add contDiff_id)
  bounds σ hσ := by
    change NullJets univ univ k (EllipticLocal.backwards i (scaled σ F))
    refine ⟨fun t ↦ (contDiff_const.mul ((hf.smooth t).comp
      (contDiff_const.add contDiff_id))).contDiffOn,?_⟩
    intro w hw
    simp only [diff_backwards]
    exact ((hf.bounds σ hσ).small w hw).backwards i

theorem shifted_support (hU : IsOpen U) (hs : K ⊆ U) (hK : IsCompact K) (i : Fin n) :
    ∃ L ⊆ U,IsCompact L ∧ ∀ᶠ t in atTop,∀ F : ℕ → Chart n → ℂ,tsupport (F t) ⊆ K →
      tsupport (backwards i F t) ⊆ L := by
  obtain ⟨L,hL,hl,_,he⟩ := moving_inside hU hs hK i
  refine ⟨L,hl,hL,?_⟩
  filter_upwards [he] with t ht G hg
  apply closure_minimal _ hL.isClosed
  intro y hy
  have h := ht (-stepVector i t + y) (hg (subset_tsupport _ hy))
  simpa only [add_neg_cancel_left] using h

end ANNS.EllipticLocal
