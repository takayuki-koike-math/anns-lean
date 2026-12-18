module

public import Oka.ForsterDirect

/-! Preservation of a chosen tuple of generators under the closed chart immersion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank StalkModule
variable {X Y : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}
variable {U Q : Opens X} {V W : Opens Y} {I : Type} [Fintype I]

namespace Direct
variable (j : OpenPart.space U ⟶ Y) (p : U) (s : I → Sec M ⊤)

theorem restore_sum (a : I → Y.LocalRing (j.base p)) :
    restore j p (combine Y.scalars (send j ∘ s) trivial a) =
      combine X.scalars s trivial (back j p ∘ a) := by
  let _ := StalkModule.structureAt X.scalars M p.val
  let _ := StalkModule.structureAt Y.scalars (sheaf j M) (j.base p)
  rw [combine,Fintype.linearCombination_apply,map_sum,combine,Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (restore_act j p (a i) (atGerm (send j (s i)) (j.base p))).trans
    (congrArg (act (back j p (a i))) (restore_global j p (s i)))

theorem spans (h : ClosedImmersion j)
    (g : generates X.scalars M p.val (fun i => atGerm (s i) p.val)) :
    generates Y.scalars (sheaf j M) (j.base p)
      (fun i => atGerm (send j (s i)) (j.base p)) := by
  let _ := StalkModule.structureAt X.scalars M p.val
  let _ := StalkModule.structureAt Y.scalars (sheaf j M) (j.base p)
  unfold generates at g ⊢
  dsimp only at g ⊢
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top] at g ⊢
  intro w
  obtain ⟨a,ha⟩ := g (restore j p w)
  choose b hb using fun i => onto j p h (a i)
  refine ⟨b,injective j p h ((restore_sum j p s b).trans ?_)⟩
  rw [show back j p ∘ b = a from funext hb]
  exact ha

end Direct
end Oka.Grauert.Forster
