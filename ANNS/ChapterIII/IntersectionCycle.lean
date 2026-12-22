module

public import ANNS.ChapterIII.IntersectionNumber
public import ANNS.ChapterIII.StrictPrime

/-! # ANNS III.2.144. The additive group of compactly supported divisors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Weil Principal Modification

def compactDivisors (R : LocRingSpC) : AddSubgroup (Weil.Divisor R) where
  carrier := {D | IsCompact (Weil.support D)}
  zero_mem' := by
    change IsCompact (Weil.support (0 : Weil.Divisor R))
    exact isCompact_empty.of_isClosed_subset (support_closed _) (by
      rintro x ⟨P,hp,_⟩
      exact (hp rfl).elim)
  neg_mem' := by
    intro D hd
    apply IsCompact.of_isClosed_subset hd (support_closed _)
    rintro x ⟨P,hp,hx⟩
    exact ⟨P,neg_ne_zero.mp hp,hx⟩
  add_mem' := by
    intro D E hd he
    apply (IsCompact.union hd he).of_isClosed_subset (support_closed _)
    rintro x ⟨P,hp,hx⟩
    by_cases e : D.val P = 0
    · exact Or.inr ⟨P,fun f => hp (show D.val P + E.val P = 0 by rw [e,f,add_zero]),hx⟩
    exact Or.inl ⟨P,e,hx⟩

abbrev Cycle (R : LocRingSpC) := ↥(compactDivisors R)

theorem Cycle.compact (D : Cycle R) : IsCompact (Weil.support D.val) := D.property

def unitCycle (P : Component R) (hc : IsCompact P.val) : Cycle R :=
  ⟨single P,show IsCompact (Weil.support (single P)) from (single_support P).symm ▸ hc⟩

theorem active_compact (D : Cycle R) (P : Component R)
    (hp : P ∈ active D.val D.compact) : IsCompact P.val :=
  D.compact.of_isClosed_subset (Component.closed P)
    (fun _ hx => ⟨P,(mem_active _ _ _).mp hp,hx⟩)

/-- A simultaneous choice of sources, only for compact prime curves. -/
abbrev Resolver (R : LocRingSpC) :=
  ∀ P : Component R, IsCompact P.val → Integration.Source R P.val

theorem exists_resolver (h : IsComplexManifold R) (input : Resolution.DesingularizationInput) :
    Nonempty (Resolver R) :=
  ⟨fun P _ => (Integration.source_of_resolution input (example_2_31_i h) P.property.1).some⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection