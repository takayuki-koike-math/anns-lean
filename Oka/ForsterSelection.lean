module

public import Oka.ForsterDualCriterion
public import Oka.ForsterRankTest

/-! Simultaneous full rank at every point of a countable family of ambient domains using n + d global parameters. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace FrameCover
variable (C : FrameCover M n d)

theorem selection :
    ∃ a : Fin (n+d) → C.Parameters, ∀ (i : C.T) (z : (C.F i).E), z ∈ (C.F i).D →
      Submodule.span ℂ (Set.range (fun k => (C.F i).vector ((a k).val i) z)) = ⊤ := by
  have h (i : C.T) (r : Fin n) := (C.test i r).generic
    ((C.F i).D.isOpen.prod isOpen_univ)
    (J := Fin (n+d)) (by rw [add_comm n]; exact enough (C.F i) (C.bound i) r)
  have t := eventually_countable_forall.mpr (fun i => eventually_countable_forall.mpr (h i))
  obtain ⟨a,ha⟩ := (dense_of_mem_residual t).nonempty
  refine ⟨a,fun i z hz => span_criterion _ ?_⟩
  intro r v
  exact ha i r (z,v) ⟨hz,trivial⟩ (C.detectable i r z hz v)

end FrameCover
end Oka.Grauert.Forster
