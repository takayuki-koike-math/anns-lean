module

public import ANNSUedaBridge.StabilityFamily

/-! # ANNS III.3.11. A common parameter neighborhood for the closed unit disk. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

def Safe (h : ℂ → ℂ) (r s : ℝ) (u : ℂ) : Prop :=
  MapsTo (trial h s u) (closedBall 0 1) (h '' ball 0 r)

theorem Disc.tube (a : Disc α r h) (hs : 0 < s) (lt : s < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ ball (α:ℂ) d, Safe h r s u := by
  let F : ℂ × ℂ → ℂ := fun p => trial h s p.1 p.2
  have v : {(α:ℂ)} ×ˢ closedBall (0:ℂ) 1 ⊆ interior (F ⁻¹' (h '' ball 0 r)) := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩
    change u = (α:ℂ) at hu
    subst u
    apply mem_interior_iff_mem_nhds.mpr
    have f : ContinuousAt F ((α:ℂ),z) := by
      have b : ContinuousAt (fun p : ℂ × ℂ => h (scale s p.2)) ((α:ℂ),z) :=
        (a.hol _ (unit_small hs lt hz)).continuousAt.comp
          (f:=fun p : ℂ × ℂ => scale s p.2) (by unfold Welding.scale; fun_prop)
      unfold F trial
      exact ContinuousAt.add (ContinuousAt.mul (by fun_prop) b) (b.pow 2)
    exact f (a.open_image.mem_nhds (a.center hs lt hz).1)
  obtain ⟨U,V,o,_,i,j,w⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) isOpen_interior v
  obtain ⟨d,hd,q⟩ := Metric.isOpen_iff.mp o _ (i (mem_singleton _))
  exact ⟨d,hd,fun u hu z hz =>
    (show (u,z) ∈ F ⁻¹' (h '' ball 0 r) from interior_subset (w ⟨q hu,j hz⟩))⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
