module

public import ANNSUedaBridge.ClosedSteinProposition
public import ANNSUedaBridge.FormalIVCoherentStalks

/-! # ANNS IV.2.17. Closed subspaces of a formal complex space -/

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

open ANNS.ChapterIV.SteinLimit

/-- IV.2.17, p. 614. The argument in fact needs only local finite generation. -/
theorem formal_of_finite_ideal (h : Intrinsic.IsFormal R)
    (hj : LocallyFinitelyGenerated J.asModule) : Intrinsic.IsFormal J.object :=
  ClosedFormal.formal_of_stalks h hj (fun x _ => (proposition_2_15 h).2 x)

/-- IV.2.17 with the coherent ideal of the statement. -/
theorem proposition_2_17 (h : Intrinsic.IsFormal R) (hj : J.IsCoherent) :
    Intrinsic.IsFormal J.object :=
  formal_of_finite_ideal h hj.1

/-- IV.2.17 with the topological support, formula (156), quotient local
rings and the chosen residue fields. -/
theorem proposition_2_17_with_formula_156 (h : Intrinsic.IsFormal R) (hj : J.IsCoherent) :
    Intrinsic.IsFormal J.object ∧
    J.support = {x | ∀ (U : Opens R.space) (b : x ∈ U) (s : Ringed.Sections R.space U),
      s ∈ J.onOpen U → R.value ⟨x,b⟩ s = 0} ∧
    Nonempty ((TopCat.Sheaf.pullback CommRingCat J.j).obj J.quotient ≅ J.object.space.sheaf) ∧
    (∀ p : J.base, Nonempty (J.Q p ≃+* J.object.space.presheaf.stalk p) ∧
      Nonempty (J.object.space.residueField p ≃+* ℂ)) :=
  proposition_2_17_data_of_stalks h hj (proposition_2_15 h).2

end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
