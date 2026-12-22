module

public import ANNSUedaBridge.FormalDiscTruncation
public import ANNSUedaBridge.FormalAdicProposition
public import ANNSUedaBridge.AdicSplitTransfer
public import ANNS.ChapterIII.StalkToGerm

/-! # ANNS IV.2.10. Completing affine space at the closed origin -/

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

open scoped Classical
namespace FormalDisc

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

namespace Point

variable (r : ℕ)

abbrev ambient := (Atlas.plain r).object

theorem complex : IsComplexSpace (ambient r) := example_2_31_i (Atlas.plain r).manifold

def variableSection (i : Fin r) : (Atlas.plain r).Ring ⊤ :=
  (Atlas.plain r).ofGood ⊤ (fun z => z i)
    (fun x _ => Atlas.plain_iff.mpr (Oka.Grauert.Coordinate.analytic_coord i x))

def equations : DefiningIdeal (ambient r) :=
  DefiningIdeal.generated (R:=ambient r) (variableSection r)

theorem coherent : (equations r).IsCoherent :=
  DefiningIdeal.generated_coherent _ (complex r).coherent

theorem support (z : Fin r → ℂ) : z ∈ (equations r).support ↔ z = 0 := by
  rw [equations,DefiningIdeal.generated_support]
  have t (i : Fin r) : (ambient r).value (U:=⊤) ⟨z,trivial⟩ (variableSection r i) = z i :=
    Atlas.value (variableSection r i) ⟨z,trivial⟩
  exact ⟨fun k => funext (fun i => (t i).symm.trans (k i)), by rintro rfl i; exact t i⟩

abbrev center : (equations r).base := ⟨(0 : Fin r → ℂ),(support r 0).mpr rfl⟩

theorem equal_center (y : (equations r).base) : y = center r :=
  Subtype.ext ((support r y.val).mp y.property)

theorem center_open : IsOpen ({center r} : Set (equations r).base) := by
  rw [Set.eq_univ_of_forall (fun y => show y ∈ ({center r} : Set (equations r).base)
    from equal_center r y)]
  exact isOpen_univ

abbrev space := FormalSpace.object (equations r)

theorem formal : Intrinsic.IsFormal (space r) := FormalSpace.formal (complex r) (coherent r)

end Point

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
