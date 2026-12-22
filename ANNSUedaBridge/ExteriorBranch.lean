module

public import ANNSUedaBridge.ExteriorSize
public import ANNSUedaBridge.ExteriorAnnularData

/-! # ANNS III.3.11. A large one-sided annulus of univalence for the external composition. -/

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
namespace CircleKAM
open Complex ANNS.AnnularCauchy
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

def exteriorMap (f : ℂ → ℂ) (h : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) :=
  h.symm (f (h z))

theorem exterior_branch (hh : Perez.ExteriorHolomorphic K h)
    (iv : f '' K = K) (inj : InjOn f (ball 0 R))
    (reg : AnalyticOnNhd ℂ f (ball 0 R))
    (q : 1 < r) (p : 0 < δ) (s : K ⊆ closedBall 0 δ) (b : δ * r ≤ R) :
    OuterBranch (exteriorMap f h) r := by
  have a : δ < R := (lt_mul_of_one_lt_right p q).trans_le b
  have j := s.trans (closedBall_subset_ball a)
  have t (z : ℂ) (hz : z ∈ annulus 1 r) := exterior_size_band hh p s b hz.1 hz.2
  have v (z : ℂ) (hz : z ∈ annulus 1 r) :=
    no_reentry hh.toExterior iv j inj hz.1 (t z hz)
  have k (z : ℂ) (hz : z ∈ annulus 1 r) : f (h z) ∈ h.target := by
    rw [hh.target]; exact v z hz
  refine ⟨q,?_,fun z hz => hh.toExterior.inverse_outside (v z hz),?_⟩
  · intro z hz
    exact ((hh.inverse _ (k z hz)).comp (reg _ (t z hz))).comp
      (hh.regular _ (hh.toExterior.source_iff.mpr hz.1))
  · intro z hz w hw e
    exact h.injOn (hh.toExterior.source_iff.mpr hz.1) (hh.toExterior.source_iff.mpr hw.1)
      (inj (t z hz) (t w hw) (h.symm.injOn (k z hz) (k w hw) e))

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
