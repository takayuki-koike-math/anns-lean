module

public import ANNSUedaBridge.FormalSpaceFull
public import ANNS.ChapterIII.ComplexSpaceMaps
public import ANNS.ChapterIII.ReductionSpace

/-! # ANNS IV.2.18. The ideal of functions vanishing everywhere and formal complex spaces (IV.2.7–9) -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace Intrinsic
open JetStage


abbrev ideal (R : LocRingSpC) : DefiningIdeal R := vanishing R Set.univ

theorem sections {A : Opens R.space} (s : Ringed.Sections R.space A) :
    s ∈ (ideal R).onOpen A ↔ ∀ y : A, R.value y s = 0 := by
  rw [ideal,vanishing_iff]
  simp

theorem radical (R : LocRingSpC) (x : R.space) :
    ((ideal R).atPoint x).IsRadical :=
  vanishing_radical R Set.univ x

theorem support (R : LocRingSpC) : (ideal R).support = Set.univ :=
  support_vanishing (all_analytic R)

abbrev stage (R : LocRingSpC) (n : ℕ) := (thick (ideal R) n).object

theorem support_stage (R : LocRingSpC) (n : ℕ) :
    (thick (ideal R) n).support = Set.univ :=
  (thick_support _ _).trans (support R)

theorem reduced (R : LocRingSpC) : Reduced (stage R 0) := by
  apply (thick (ideal R) 0).reduced_iff.mpr
  intro p
  change ((powerIdeal (ideal R) (0 + 1)).atPoint p.val).IsRadical
  rw [power_at,Nat.zero_add,pow_one]
  exact radical R p.val

/-- IV.2.7. The second condition uses the canonical map, whose underlying
homeomorphism is the inclusion of the full support. -/
structure IsFormal (R : LocRingSpC) : Prop where
  finite : ∀ n, IsComplexSpace (stage R n)
  complete : IsIso (FormalSpace.inclusionMap (ideal R))

theorem criterion (R : LocRingSpC) :
    IsFormal R ↔ (∀ n, IsComplexSpace (stage R n)) ∧
      ∀ p : (ideal R).base, Bijective (Model.entry (ideal R) p) :=
  ⟨fun h => ⟨h.finite,(FormalSpace.isIso_criterion _ (support R)).mp h.complete⟩,
   fun h => ⟨h.1,(FormalSpace.isIso_criterion _ (support R)).mpr h.2⟩⟩

theorem coherent (h : IsComplexSpace R) : (ideal R).IsCoherent :=
  theorem_2_163 h (all_analytic R)

theorem example_2_9 (h : IsComplexSpace R) : IsFormal R :=
  ⟨jet_complex h (coherent h),FormalSpace.full_iso h (coherent h) (support R)⟩

end Intrinsic
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
