module

public import Oka.ForsterDirectGeneration

/-! Recovering an equation in the original stalk from a solution on a chart. -/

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

theorem solved (j : OpenPart.space U ⟶ Y)
    (s : I → Sec M ⊤) (t : Sec M ⊤) (v : I → Coeff Y.R V)
    (e : lin (send j ∘ s) le_top v = rst (sheaf j M) le_top (send j t))
    (p : U) (hp : j.base p ∈ V) :
    combine X.scalars s (show p.val ∈ (⊤ : Opens X) from trivial)
      (fun i => back j p (StalkRing.germ Y.R hp (v i))) = atGerm t p.val := by
  have k := combine_germs Y.scalars (send j ∘ s) le_top hp v
  unfold lin at e
  rw [e,ComplexStalk.at_res] at k
  exact (restore_sum j p s _).symm.trans
    ((congrArg (restore j p) k).trans (restore_global j p t))

end Direct
end Oka.Grauert.Forster
