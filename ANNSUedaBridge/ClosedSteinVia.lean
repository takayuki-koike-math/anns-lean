module

public import ANNSUedaBridge.ClosedSteinInside

/-! # ANNS IV.2.17. Comparison with restriction to an analytic subspace -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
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

theorem via_surjective {P : Sh R} (f : M ⟶ N) (e : N ≅ P) (g : M ⟶ P)
    (w : g = f ≫ e.hom) (l : Surjective (f.val.app (op B))) :
    Surjective (g.val.app (op B)) := by
  rw [w]
  exact after_surjective f e l

theorem via_zero {P : Sh R} (f : M ⟶ N) (e : N ≅ P) (g : M ⟶ P)
    (w : g = f ≫ e.hom) (s : Coherence.Sec M B) :
    g.val.app (op B) s = 0 ↔ f.val.app (op B) s = 0 := by
  rw [w]
  exact after_zero f e s

def combined (J : DefiningIdeal R) (n : ℕ) :
    direct (ambientMap (layer R n) J) ≅ quotient J n :=
  reorder J n ≪≫ (levelIso J n).symm

theorem hfact (J : DefiningIdeal R) (n : ℕ) :
    horizontal J n = again (layer R n).inclusionMap (onLayer J n).inclusionMap ≫
      (combined J n).hom := rfl


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
