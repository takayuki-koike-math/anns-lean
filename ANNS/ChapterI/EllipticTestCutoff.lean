module

public import ANNS.ChapterI.EllipticTestFamilies
public import ANNS.ChapterI.EllipticDifferenceLower

/-! # Cutoffs of bounded test families and the lost derivative in a commutator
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

theorem TestFamily.localize (h : TestFamily k F) (K : Set (Chart n))
    {σ : ℕ → ℂ} (hσ : Tendsto σ atTop (𝓝 0)) :
    NullJets univ K k (scaled σ F) := by
  have hv := h.bounds σ hσ
  refine ⟨hv.smooth,fun w hw ↦ ?_⟩
  obtain ⟨u,hu,he⟩ := hv.small w hw
  exact ⟨u,hu,he.mono fun _ ht ↦ ht.mono fun x hx _ ↦ hx (mem_univ x)⟩

theorem TestFamily.cut (h : TestFamily k F) {c : Chart n → ℂ} (hc : ContDiff ℝ ∞ c)
    (hs : HasCompactSupport c) : TestFamily k (fun t y ↦ c y * F t y) where
  smooth t := hc.mul (h.smooth t)
  bounds σ hσ := by
    have he : scaled σ (fun t y ↦ c y * F t y) = fun t y ↦ c y * scaled σ F t y := by
      funext t y
      exact mul_left_comm _ _ _
    rw [he]
    have hh := (h.localize _ hσ).mul isOpen_univ (subset_univ _) hs hc.contDiffOn
    refine ⟨hh.smooth,fun w hw ↦ (hh.small w hw).extend ?_⟩
    exact Eventually.of_forall fun t x hx ↦ image_eq_zero_of_notMem_tsupport
      (fun h' ↦ hx (tsupport_mul_subset_left (f := c) (g := scaled σ F t)
        (diff_support w _ h')))

theorem TestFamily.commutator (h : TestFamily m F) (w : List (Fin n))
    (hw : w.length ≤ m) {c : Chart n → ℂ} (hc : ContDiff ℝ ∞ c) (hK : IsCompact K) :
    ∀ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) →
      NullJets univ K 1 (scaled σ (fun t y ↦
        diff w (fun x ↦ c x * F t x) y - c y * diff w (F t) y)) := by
  intro σ hσ
  have hh := (h.localize K hσ).commutator isOpen_univ (subset_univ _) hK hc.contDiffOn w
    (k := 1) (by omega)
  refine hh.congr isOpen_univ (subset_univ _) ?_
  intro t y _
  have he : (fun x ↦ c x * scaled σ F t x) = fun x ↦ σ t * (c x * F t x) :=
    funext fun x ↦ mul_left_comm _ _ _
  dsimp only
  rw [he,diff_scale _ _ (hc.mul (h.smooth t)),scaled]
  change _ - _ * diff w (fun x ↦ σ t * F t x) y = _
  rw [diff_scale _ _ (h.smooth t)]
  ring

end ANNS.EllipticLocal
