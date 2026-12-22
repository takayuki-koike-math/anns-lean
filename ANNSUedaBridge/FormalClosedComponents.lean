module

public import ANNSUedaBridge.FormalClosedAdic
public import ANNSUedaBridge.FormalClosedJets

/-! # ANNS IV.2.17. Representing a formal section at every level of the ambient module -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 190000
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

theorem apply_comp {P : Sh R} (f : M ⟶ N) (g : N ⟶ P) (l : M ⟶ P)
    (e : f ≫ g = l) (B : Opens R.space) (s : Coherence.Sec M B) :
    g.val.app (op B) (f.val.app (op B) s) = l.val.app (op B) s :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.val.app (op B)) e) s

theorem apply_injective (e : M ≅ N) (B : Opens R.space) :
    Injective (e.inv.val.app (op B)) :=
  LeftInverse.injective (g:=fun t => e.hom.val.app (op B) t)
    (fun s => apply_comp _ _ _ e.inv_hom_id B s)

abbrev Full (J : DefiningIdeal R) (B : Opens R.space) := formal (inherited J) (J.pre B)

def expand (J : DefiningIdeal R) (B : Opens R.space) :
    Coherence.Sec (closedModule J) B → Full J B :=
  Model.restrictAnalytic (inherited J) (inherited J).support (J.pre B)

def trace (J : DefiningIdeal R) (n : ℕ) (B : Opens R.space) (t : Full J B) :
    Coherence.Sec (finiteModule J n) B := jet (inherited J) n (J.pre B) t


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
