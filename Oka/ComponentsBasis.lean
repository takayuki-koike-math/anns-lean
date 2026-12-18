module

public import Oka.ComponentsAlongIdeal
public import Oka.ComponentsColumns

/-! A single generating family that has minimal cardinality along a subset gives bases simultaneously in all reduced restriction stalks there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}
variable {M : SheafOfModules.{0} S} {I : Type} [Fintype I] (s : I → Sec M U)
variable (hc : (D.map ⊤).comp c = b.scalars)

theorem germs_onto (h : Generates M s) (hp : p ∈ U) :
    Function.Surjective (combine c s hp) := by
  let _ := structureAt c M p
  apply LinearMap.range_eq_top.mp
  rw [combine,Fintype.range_linearCombination]
  exact germs_generate c h hp

variable (k : Generates M s) (d : ∀ y ∈ U, y ∈ E → size D c M y = Fintype.card I)
include k d hc

theorem relations (hp : p ∈ U) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    JetLength.condition (along D E p) (germs c s hp) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  dsimp only
  intro z h j
  obtain ⟨V,i,hv,w,t,u⟩ := LocalRank.realize c s hp z h le_rfl hp
  rw [← u]
  refine ⟨V,hv,w j,?_,rfl⟩
  exact fun y hy => minimal_relation D c M y.val b hc k
    (d y.val (i y.property) hy) i y.property w t j

theorem basis_at (hp : p ∈ U) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    Function.Bijective (columns (along D E p) (germs c s hp)) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  exact columns_bijective _ _ (germs_onto c s k hp) (relations D b c s hc k d hp)

def basis (hp : p ∈ U) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    Module.Basis I (stalk S p ⧸ along D E p)
      (reducedVectors (along D E p) (ComplexStalk.G c M p)) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  exact columnBasis _ _ (germs_onto c s k hp) (relations D b c s hc k d hp)
end Oka.Grauert.Components
