module

public import ANNSUeda.ChapterV.End
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected

/-! # ANNS V.4.6(ii). Connectedness of a punctured complex normal disc. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


open Metric OpenPartialHomeomorph

theorem punctured_ball {a : ℝ} (ha : 0 < a) :
    IsPreconnected (ball (0:ℂ) a \ {0}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := univBall (0:ℂ) a
  have he : e.source = univ := univBall_source _ _
  have ht : e.target = ball 0 a := univBall_target _ ha
  have h0 : e 0 = 0 := univBall_apply_zero _ _
  have hmem (x : ℂ) : x ∈ e.source := he.symm ▸ mem_univ x
  have h : e '' ({(0:ℂ)}ᶜ) = ball 0 a \ {0} := by
    rw [← ht]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e.map_source (hmem x),fun hh => hx (e.injOn (hmem x) (hmem 0)
        (Eq.trans (show e x = 0 from hh) h0.symm))⟩
    · rintro ⟨hy,hy'⟩
      refine ⟨e.symm y,?_,e.right_inv hy⟩
      intro hne
      exact hy' (show y = 0 from (e.right_inv hy).symm.trans ((congrArg e hne).trans h0))
  rw [← h]
  exact (isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ)).isPreconnected.image e
      (e.continuousOn.mono fun x _ => hmem x)

end
end ANNS.ChapterV
