module

public import Oka.RegularAlgebra
public import Oka.RegularCriterion
public import Oka.FormalComparisonStalk

/-! Weak regularity on the local module, using the actual action of the analytic local ring on the stalk. -/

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

def Weak (L : SheafOfModules.{0} S) (l : List (Coeff S ⊤)) : Prop :=
  let _ := StalkRing.ring D p
  let _ := structureAt c L p
  IsWeaklyRegular (G c L p) (l.map (global S p))

def BaseRegular (l : List (Coeff S ⊤)) : Prop :=
  let _ := StalkRing.ring D p
  IsWeaklyRegular (stalk S p) (l.map (global S p))

theorem flat_weak (h : BaseRegular D p l)
    (f : let _ := StalkRing.ring D p
         let _ := structureAt c L p
         Module.Flat (stalk S p) (G c L p)) : Weak D c p L l := by
  let _ := StalkRing.ring D p
  let _ := structureAt c L p
  let _ : Module.Flat (stalk S p) (G c L p) := f
  exact on_flat (M := G c L p) (l := l.map (global S p)) h

theorem weak_cons (z : Coeff S ⊤) (e : L ⟶ K)
    (he : Function.Surjective (morph c p e))
    (k : ∀ x, morph c p e x = 0 ↔ ∃ y, scale D c L p z y = x) :
    Weak D c p L (z :: l) ↔
      Function.Injective (scale D c L p z) ∧ Weak D c p K l := by
  let _ := StalkRing.ring D p
  let _ := structureAt c L p
  let _ := structureAt c K p
  have eq : (fun y : G c L p => global S p z • y) = ⇑(scale D c L p z) :=
    funext (global_act c L p D z)
  have w (x : G c L p) :
      FormalComparison.linear c p e x = 0 ↔ ∃ y, global S p z • y = x := by
    simp only [show ∀ y : G c L p, global S p z • y = scale D c L p z y from
      global_act c L p D z]
    exact k x
  refine (initial (FormalComparison.linear c p e) he w (l.map (global S p))).trans ?_
  exact and_congr_left fun _ => iff_of_eq (congrArg Function.Injective eq)
end Oka.Grauert.RegularSequence
