module

public import ANNSUedaBridge.HermanEscapeCriterion

/-! # ANNS III.3.11. An analytic conjugacy occurs on arbitrarily late strips. -/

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

open Herman CircleKAM Renormalization

/-- The arithmetic part of the global criterion. Constructing the
renormalizations and returning to the initial coordinate are separate
steps. Only estimates on a tail are required here. -/
theorem remark_3_11_tail {θ C : ℝ} {w : ℕ → ℝ}
    {V : ℕ → CircleDeg1Liftˣ} {F : ℕ → ℂ → ℂ}
    (h : IsHerman θ) (l : Tendsto w atTop atTop) (p : 1 ≤ C)
    (g : ∀ᶠ n in atTop, Growth C (cost θ n) (w n) (w (n+1)))
    (f : ∀ᶠ n in atTop, Wide (V n) (F n) (alpha θ n) (w n)) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ L : CircleDeg1Liftˣ, PreservesUnitOrientation (unitCircleHomeomorph L) ∧
      Welding.HolomorphicTrace (unitCircleHomeomorph L) ∧
      Welding.HolomorphicTrace (unitCircleHomeomorph L).symm ∧
      ∀ z, unitCircleHomeomorph (V n) (unitCircleHomeomorph L z) =
        unitCircleHomeomorph L (CircleKAM.point (alpha θ n) * z) := by
  intro N
  obtain ⟨n,b,hn,wide⟩ := frequently_atTop.mp
    ((threshold_frequently h l p g).and_eventually f) N
  obtain ⟨_,L,_,_,_,_,u,v,t⟩ := remark_3_11_quantitative
    (g:=unitCircleHomeomorph (V n)) (irrational h.1 n) (brjuno_shift h.1 h.2.1 n)
    wide hn (point_map _)
  exact ⟨n,b,L,unitCircleHomeomorph_positive L,u,v,t⟩
end
end ANNS.ChapterIII.Dynamics
