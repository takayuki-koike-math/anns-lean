module

public import ANNS.ChapterIII.CircleExternalConjugacy
public import ANNS.ChapterIII.CircleRadial

/-! # ANNS III.3.11. Extending a given one-sided branch up to and including the unit circle. -/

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
open scoped ComplexConjugate
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}
structure OuterBranch (G : ℂ → ℂ) (r : ℝ) : Prop where
  width : 1 < r
  hol : AnalyticOnNhd ℂ G (annulus 1 r)
  side : ∀ z ∈ annulus 1 r, 1 < ‖G z‖
  inj : InjOn G (annulus 1 r)


def joinOuter (G H : ℂ → ℂ) (z : ℂ) := if 1 < ‖z‖ then G z else H z

theorem OuterBranch.join (t : OuterBranch G r) (H : ℂ → ℂ) :
    OuterBranch (joinOuter G H) r := by
  have j : EqOn G (joinOuter G H) (annulus 1 r) :=
    fun _ hz => (ite_eq_left hz.1).symm
  refine ⟨t.width,?_,?_,?_⟩
  · intro z hz
    apply (t.hol _ hz).congr
    filter_upwards [(annulus_open 1 r).mem_nhds hz] with _ hw
    exact j hw
  · intro z hz
    rw [← j hz]
    exact t.side _ hz
  · intro z hz w hw e
    exact t.inj hz hw ((j hz).trans (e.trans (j hw).symm))

theorem join_outer_extends (b : Collar.Extends g H) (p : 1 < t)
    (v : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < t → H z = G z) :
    Collar.Extends g (joinOuter G H) := by
  have a (z : Circle) : H =ᶠ[𝓝 (z:ℂ)] joinOuter G H := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds
      (show ‖(z:ℂ)‖ < t by rwa [Circle.norm_coe]))] with w hw
    by_cases c : 1 < ‖w‖
    · rw [joinOuter,ite_eq_left c,v w c hw]
    · rw [joinOuter,ite_eq_right c]
  exact ⟨fun z => (b.hol z).congr (a z),
    fun z => (a z).eq_of_nhds.symm.trans (b.agrees z)⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
