module

public import ANNSUedaBridge.ClosedSteinGenerators

/-! # ANNS IV.2.17. Coefficients in the ambient ring and multiplication after restriction -/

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

abbrev coeff (R : LocRingSpC) (B : Opens R.space) :=
  Coherence.Coeff (ComplexGeometry.structureSheaf R) B

def functionView (D : DefiningIdeal R) (B : Opens R.space) :
    Coherence.Sec (closedModule D) B →+ D.ring (D.pre B) where
  toFun := asRing D B
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem view_sum (D : DefiningIdeal R) {r : ℕ}
    (s : Fin r → Ringed.Sections R.space B)
    (a : Fin r → Coherence.Sec (closedModule D) B) :
    functionView D B (∑ i, (show coeff R B from s i) • a i) =
      ∑ i, functionView D B (a i) • D.restriction B (s i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change D.restriction B (s i) * functionView D B (a i) = functionView D B (a i) * D.restriction B (s i)
  exact mul_comm _ _

theorem in_span_iff (D : DefiningIdeal R) {r : ℕ}
    (s : Fin r → Ringed.Sections R.space B)
    (z : Coherence.Sec (closedModule D) B) :
    asRing D B z ∈ Ideal.span (range fun i => D.restriction B (s i)) ↔
      ∃ a : Fin r → Coherence.Sec (closedModule D) B, ∑ i, (show coeff R B from s i) • a i = z := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    exact (view_sum D s a).trans ha
  rintro ⟨a,rfl⟩
  exact ⟨a,(view_sum D s a).symm⟩


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
