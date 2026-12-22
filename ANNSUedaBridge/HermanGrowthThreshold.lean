module

public import ANNSUedaBridge.HermanGrowthOrbit

/-! # ANNS III.3.11. Arbitrarily late entries into the range of the local theorem. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}

theorem threshold_frequently (h : IsHerman θ)
    (l : Tendsto w atTop atTop) (p : 1 ≤ C)
    (g : ∀ᶠ n in atTop, Growth C (cost θ n) (w n) (w (n+1))) :
    ∃ᶠ n in atTop, sufficientWidth (alpha θ n) ≤ w n := by
  rw [frequently_atTop]
  intro N
  obtain ⟨n,hn,b⟩ := width_overtakes h l p g 664000 N
  exact ⟨n,hn,(threshold_linear (irrational h.1 n)).trans b⟩

theorem conjugacies_frequently (h : IsHerman θ)
    (l : Tendsto w atTop atTop) (p : 1 ≤ C)
    (g : ∀ᶠ n in atTop, Growth C (cost θ n) (w n) (w (n+1)))
    {V : ℕ → CircleDeg1Liftˣ} {F : ℕ → ℂ → ℂ}
    (f : ∀ᶠ n in atTop, Wide (V n) (F n) (alpha θ n) (w n)) :
    ∃ᶠ n in atTop, RotationConjugate (V n) (alpha θ n) := by
  refine ((threshold_frequently h l p g).and_eventually f).mono ?_
  intro n a
  exact a.2.rotation_conjugate (irrational h.1 n) (brjuno_shift h.1 h.2.1 n) a.1

end Herman
end
end ANNS.ChapterIII.Dynamics
