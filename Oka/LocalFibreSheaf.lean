module

public import Oka.LocalCompletionModel
public import Oka.FibreOpenInclusion
public import Oka.NaturalExcision

/-! The infinitesimal fibre sheaves on the original topological fibre, including the transition maps on ordinary cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)



abbrev truncation (n : ℕ) := Q (openLift u P.U) (localSource (f := f) M P.U) (mixed P.list n)

abbrev fibreSheaf (n : ℕ) : AbSheaf (Fiber f p) :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{0} (fibreInc f P.U P.x)).obj
    (under (truncation u M p P n))

def cohomology (n : ℕ) : ModuleCat.{0} ℂ :=
  let _ := ClosedSupport.complex (fibreInc f P.U P.x)
    ((pull (openLift u P.U).σ ⊤).comp (subScalars P.U c)) (truncation u M p P n) q
  ModuleCat.of ℂ ((fibreSheaf u M p P n).H q)

abbrev reduction (k n : ℕ) :
    truncation u M p P (k+n) ⟶ truncation u M p P n :=
  arrow (openLift u P.U) (𝟙 (localSource (f := f) M P.U))
      (mixed_le P.list (Nat.le_add_left n k))

abbrev fibreMap (k n : ℕ) : fibreSheaf u M p P (k+n) ⟶ fibreSheaf u M p P n :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{0} (fibreInc f P.U P.x)).map
    ((SheafOfModules.toSheaf _).map (reduction u M p P k n))

def transition : Tower.Transitions (fun n => ↥(cohomology u M q c p P n)) :=
  fun k n => Canonical.viaMap (reduction u M p P k n) (openLift u P.U).σ q (subScalars P.U c)
    (fibreInc f P.U P.x)

theorem transition_apply (k n : ℕ) (v : cohomology u M q c p P (k+n)) :
    transition u M q c p P k n v = Sheaf.H.map (fibreMap u M p P k n) q v := rfl

abbrev compatible := ↥(Tower.limit (transition u M q c p P))

end Oka.Grauert.LocalAdic
