module

public import Oka.ForsterJetMap
public import Oka.JetInterpolationDiscrete

/-! First jets of any coherent module on a Stein space are represented by global sections, including over nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace First

theorem onto (H : IsStein X.A) (m : Coherent X.R M) (x : X) :
    Function.Surjective (sectionJet (M := M) x) := by
  intro t
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (kernel M x) t
  have e : Remmert.Isolated ({x} : Set X) := finite_isolated (Set.finite_singleton _)
  let v : ∀ y : ({x} : Set X), G X.scalars M y.val :=
    fun y => (show x = y.val from Eq.symm y.property) ▸ a
  obtain ⟨s,hs⟩ := JetInterpolation.jets X.T X.scalars X.atlas m H e (fun _ => 2) v
  refine ⟨s,?_⟩
  change mk M x (atGerm s x) = mk M x a
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hs ⟨x,rfl⟩)

end First
end Oka.Grauert.Forster
