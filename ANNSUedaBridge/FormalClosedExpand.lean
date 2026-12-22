module

public import ANNSUedaBridge.FormalClosedComponents

/-! # ANNS IV.2.17. Reduction as a section of the module quotient -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 115000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

theorem read_app (f : S ⟶ R) (g : T ⟶ S) (B : Opens R.space)
    (s : Coherence.Sec (direct f) B) :
    (again f g).val.app (op B) s = g.val.c.app (op ((Opens.map f.val.base).obj B)) s := rfl

def component (J : DefiningIdeal R) (n : ℕ) (B : Opens R.space) (t : Full J B) :
    Coherence.Sec (quotient J n) B := (levelIso J n).inv.val.app (op B) (trace J n B t)

theorem trace_expand (J : DefiningIdeal R) (n : ℕ) (B : Opens R.space)
    (s : Coherence.Sec (closedModule J) B) :
    trace J n B (expand J B s) = (toLevel J n).val.app (op B) s := by
  refine Eq.trans ?_ (read_app J.inclusionMap (equations J n).inclusionMap B s).symm
  exact jet_analytic (inherited J) (J.pre B) n s

theorem component_expand (J : DefiningIdeal R) (n : ℕ) (B : Opens R.space)
    (s : Coherence.Sec (closedModule J) B) :
    component J n B (expand J B s) = (reduce J n).val.app (op B) s :=
  (congrArg ((levelIso J n).inv.val.app (op B)) (trace_expand J n B s)).trans
    (apply_comp (toLevel J n) (levelIso J n).inv (reduce J n) (level_inv J n) B s)


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
