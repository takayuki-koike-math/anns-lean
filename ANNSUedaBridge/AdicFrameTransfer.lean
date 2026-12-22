module

public import ANNSUedaBridge.AdicFrameEntries
public import ANNSUedaBridge.AdicSheafCanonical

/-! # ANNS IV.6.1–4 and IV.6.15. Transferring unit coordinates along the finer filtration -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

open Change Change.Tower
namespace Completed
variable {D : DefiningIdeal L.object} (a : P.Completed J)

variable (e : J.support = D.support) (q : Change.Model.Finer J D)

def transferUnit (n : ℕ) (i : I) (x : X) (hx : x ∈ D.support) (hi : x ∈ P.U i) :
    (Q D n x)ˣ :=
  Units.map ((Tower.level _ n).comp (Tower.changeRing (Change.Model.refines q x))).toMonoidHom
    (a.entryUnit i x (e.ge hx) hi)

theorem transfer_formula (i : I) (hx : x ∈ D.support) (hi : x ∈ P.U i) {m : ℕ}
    (g : (J.atPoint x)^(m+1) ≤ (D.atPoint x)^(n+1)) :
    (a.transferUnit e q n i x hx hi).val =
      Tower.factor g ((a.frame m).val i x (e.ge hx) hi).val :=
  Tower.project (Change.Model.refines q x) (a.entries i x (e.ge hx) hi) g

theorem transfer_glue (i j : I) (hx : x ∈ D.support) (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    proj D n x (germ L x (P.g i j)) * (a.transferUnit e q n j x hx hj).val =
      (a.transferUnit e q n i x hx hi).val := by
  obtain ⟨m,g⟩ := Change.Model.refines q x n
  rw [a.transfer_formula e q i hx hi g,a.transfer_formula e q j hx hj g]
  exact (map_mul (Tower.factor g) (proj J m x (germ L x (P.g i j)))
    ((a.frame m).val j x (e.ge hx) hj).val).symm.trans
      (congrArg (Tower.factor g) ((a.frame m).glues i j x (e.ge hx) hi hj))

end Completed
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
