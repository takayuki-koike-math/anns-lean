module

public import Oka.ForsterJetTest

/-! Selection of a common tuple spanning all attainable first jets in the ambient patches. -/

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

theorem jet_selection :
    ∃ a : Fin (n * (d+1) + d) → C.Parameters, ∀ (i : C.T) (z : (C.F i).D)
        (b : C.Parameters), (C.F i).jetMap z (b.val i) ∈
        Submodule.span ℂ (Set.range fun k => (C.F i).jetMap z ((a k).val i)) := by
  have h (i : C.T) (r : Fin (C.F i).length) := (C.jetTest i r).generic
    ((C.F i).D.isOpen.prod isOpen_univ) (C.jet_bound i r)
  have t := eventually_countable_forall.mpr (fun i => eventually_countable_forall.mpr (h i))
  obtain ⟨a,ha⟩ := (dense_of_mem_residual t).nonempty
  refine ⟨a,fun i z b => span_of_tests _ _ ?_⟩
  intro r v hv
  exact ha i r (z.val,v) ⟨z.property,trivial⟩ ⟨b,hv⟩

end FrameCover
end Oka.Grauert.Forster
