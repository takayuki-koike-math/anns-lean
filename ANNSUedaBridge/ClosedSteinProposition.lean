module

public import ANNSUedaBridge.ClosedSteinOnto
public import ANNS.ChapterIII.ExtendedOperations

/-! # ANNS IV.2.17. Closed formal subspaces using only the stalk assertion of IV.2.15 -/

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

/-- The underlying closed subset Y is analytic on the reduction, and
in fact on every finite layer. -/
theorem analytic_locus (hj : LocallyFinitelyGenerated J.asModule)
    (n : ℕ) : AnalyticGeometry.AnalyticSubset (Intrinsic.stage R n)
      ((layer R n).inclusionMap.val.base ⁻¹' J.support) := by
  rw [← Resolution.extend_support]
  exact AnalyticGeometry.analytic_support (onLayer J n) (Resolution.extend_finite _ hj)

/-- The only remaining condition for a locally finitely generated ideal is
separatedness at the germs of the completion. -/
theorem formal_iff_entry_injective (h : Intrinsic.IsFormal R)
    (hj : LocallyFinitelyGenerated J.asModule) :
    Intrinsic.IsFormal J.object ↔ ∀ p : (Intrinsic.ideal J.object).base,
      Injective (Model.entry (Intrinsic.ideal J.object) p) := by
  rw [Intrinsic.criterion]
  exact ⟨fun t p => (t.2 p).1,
    fun t => ⟨finite h hj, fun p => ⟨t p,intrinsic_entry_surjective h hj p⟩⟩⟩

end ClosedFormal

/-- ANNS IV.2.17 using only the Noetherian stalk conclusion of IV.2.15.
The hypothesis on the structural sheaf in IV.2.16(i) is unnecessary. -/
theorem proposition_2_17_of_stalks (h : Intrinsic.IsFormal R) (hj : J.IsCoherent)
    (hn : ∀ x : R.space, IsNoetherianRing (LocalRing R x)) : Intrinsic.IsFormal J.object :=
  ClosedFormal.formal_of_stalks h hj.1 (fun x _ => hn x)

/-- The formal space with the original definition (156), including the
topological support, the sheaf, the quotient stalks and the residue fields. -/
theorem proposition_2_17_data_of_stalks (h : Intrinsic.IsFormal R) (hj : J.IsCoherent)
    (hn : ∀ x : R.space, IsNoetherianRing (LocalRing R x)) :
    Intrinsic.IsFormal J.object ∧
    J.support = {x | ∀ (U : Opens R.space) (b : x ∈ U) (s : Ringed.Sections R.space U),
      s ∈ J.onOpen U → R.value ⟨x,b⟩ s = 0} ∧
    Nonempty ((TopCat.Sheaf.pullback CommRingCat J.j).obj J.quotient ≅ J.object.space.sheaf) ∧
    (∀ p : J.base, Nonempty (J.Q p ≃+* J.object.space.presheaf.stalk p) ∧
      Nonempty (J.object.space.residueField p ≃+* ℂ)) :=
  ⟨proposition_2_17_of_stalks h hj hn,ClosedFormal.support_description J,
    J.formula_156.2.1,J.formula_156.2.2.2.2.2⟩


end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
