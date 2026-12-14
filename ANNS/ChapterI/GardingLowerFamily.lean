module

public import ANNS.ChapterI.GardingParts
public import ANNS.ChapterI.EllipticCommutator

/-! # Bounded jets of order m with small lower jets on a compact carrier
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
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}

variable {K : Set (Chart n)} {F G : ℕ → Chart n → ℂ} {c a : Chart n → ℂ}
    {p q : List (Fin n)}

structure LowerFamily (K : Set (Chart n)) (m : ℕ) (F : ℕ → Chart n → ℂ) : Prop where
  lower : NullJets univ K (m-1) F
  bound : ∀ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) → NullJets univ K m (scaled σ F)

theorem LowerFamily.smooth (h : LowerFamily K m F) (t : ℕ) : ContDiff ℝ ∞ (F t) :=
  contDiffOn_univ.mp (h.lower.smooth t)

theorem LowerFamily.multiply (h : LowerFamily K m F) (hK : IsCompact K)
    (hc : ContDiff ℝ ∞ c) : LowerFamily K m (fun t y ↦ c y * F t y) := by
  refine ⟨h.lower.mul isOpen_univ (subset_univ _) hK hc.contDiffOn,?_⟩
  intro σ hσ
  refine ((h.bound σ hσ).mul isOpen_univ (subset_univ _) hK hc.contDiffOn).congr
    isOpen_univ (subset_univ _) ?_
  intro t y _
  exact mul_left_comm _ _ _

theorem LowerFamily.jet_bound (h : LowerFamily K m F) (hp : p.length ≤ m) :
    FamilyBound K (fun t ↦ diff p (F t)) := by
  intro σ hσ
  apply ((h.bound σ hσ).small p hp).congr
  intro t y _
  exact congrFun (diff_scale p (σ t) (h.smooth t)) y

theorem LowerFamily.commutator (h : LowerFamily K m F) (hK : IsCompact K)
    (hc : ContDiff ℝ ∞ c) (hp : p.length ≤ m) :
    Vanishes K (fun t y ↦ diff p (fun z ↦ c z * F t z) y - c y * diff p (F t) y) :=
  commutator_vanishes isOpen_univ (subset_univ _) hK hc.contDiffOn p
    (fun l hl ↦ h.lower.lower (by omega))

theorem FamilyBound.pair_small (hf : FamilyBound K F) (hg : Vanishes K G)
    (hz : ∀ᶠ t in atTop,∀ x ∉ K,F t x = 0 ∨ G t x = 0) :
    Tendsto (fun t ↦ testPair (F t) (G t)) atTop (𝓝 0) := by
  have ht := hg.pair hf (hz.mono (fun _ h x hx ↦ (h x hx).symm))
  simpa only [Function.comp_def,testPair_flip,map_zero] using
    (Complex.continuous_conj.tendsto _).comp ht

theorem FamilyBound.multiplier (hf : FamilyBound K F) (hK : IsCompact K)
    (hc : ContDiff ℝ ∞ c) : FamilyBound K (fun t y ↦ c y * F t y) := by
  intro σ hσ
  exact ((hf σ hσ).mul hK hc.continuous.continuousOn).congr
    (fun _ _ _ ↦ mul_left_comm _ _ _)

end ANNS.EllipticLocal
