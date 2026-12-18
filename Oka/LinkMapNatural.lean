module

public import Oka.SyzygyPushforward
public import Oka.CechLeray

/-! Mapping the staircase between a Čech cochain and a syzygy section along a map of injective resolutions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Cartan Serre Resolution Canonical
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N L : SheafOfModules.{0} R} {I : Type} {Ω : I → Opens X}
variable {U : Opens X} {l : List I} {n q r : ℕ}
variable (a : M ⟶ N) {P : InjectiveResolution M} (Q : InjectiveResolution N)

theorem act_comp (b : N ⟶ L) (x : Co M Ω U l n) :
    act b (act a x) = act (a ≫ b) x := by
  funext t
  rfl

theorem Link.mapped {x : Co (syz P n) Ω U l (q+1)} {t : Sec (syz P r) U}
    (h : Link P Ω U l x t) :
    Link Q Ω U l (act (syzMap a P Q n) x) (action (syzMap a P Q r) U t) := by
  induction h with
  | base t =>
    rw [← δ_act, show act _ (aug Ω l t) = aug Ω l (action (syzMap a P Q _) U t) from
      at_zero _ _ rfl]
    exact .base _
  | @next n q r x t y e _ ih =>
    refine .next (act ((InjectiveResolution.desc a Q P).f n) y) ?_ ?_
    · rw [δ_act,e,act_comp,act_comp,syzMap_inc]
    · rw [act_comp,← proj_syzMap,← act_comp]
      exact ih
end Oka.Grauert.Cech
