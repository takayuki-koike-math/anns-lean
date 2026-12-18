module

public import Oka.RegularSystem
public import Oka.StalkAdicModel
public import Oka.AdicClosedFibre

/-! The first infinitesimal level for a system of parameters has the usual source, the residue vector space of a stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {L K N : SheafOfModules.{0} S} {l : List (Coeff S ⊤)}

theorem mixed_one (l : List (Coeff S ⊤)) : mixed l 1 = l := by
  simp [mixed]

theorem spans_iff : Spans D p l ↔ germIdeal p l = maximal D p := by
  let _ := StalkRing.ring D p
  let _ := Adic.ring D
  change Ideal.ofList (l.map (global S p)) = maximal D p ↔
    Ideal.map (global S p) (Ideal.ofList l) = maximal D p
  rw [Ideal.map_ofList]

theorem first_multiples (L : SheafOfModules.{0} S) (e : Spans D p l) :
    LocalRank.multiples D c L p = Adic.multiples D c p L (mixed l 1) :=
  powers_eq c L p D l _ ((spans_iff D p).mp e) 1

def firstEquiv (L : SheafOfModules.{0} S) (e : Spans D p l) :
    LocalRank.space D c L p ≃ₗ[ℂ] residue D c p L (mixed l 1) :=
  Submodule.quotEquivOfEq _ _ (first_multiples D c p L e)

theorem firstEquiv_apply (e : Spans D p l) (v : G c L p) :
    firstEquiv D c p L e (LocalRank.project D c L p v) = Submodule.Quotient.mk v :=
  rfl
end Oka.Grauert.RegularSequence
