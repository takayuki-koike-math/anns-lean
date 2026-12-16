module

public import Oka.LocalCompletionModel

/-! The ideal-adic filtration on a higher image stalk and its change to a set of local generators. -/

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



def filtration (J : Ideal (stalk S p)) (n : ℕ) : Submodule ℂ (E u q c p M) :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := structureAt c (Parameter.image u M q) p
  let _ := tower c (Parameter.image u M q) p
  (Tower.powPiece J (E u q c p M) n).restrictScalars ℂ

abbrev jet (J : Ideal (stalk S p)) (n : ℕ) := E u q c p M ⧸ filtration u M q c p J n

theorem filtration_open (v : localE u M q c P.U P.x) (n : ℕ) :
    imageOpen u M q c P.U P.x v ∈ filtration u M q c p I n ↔
      v ∈ multiples (openThick D P.U) (subScalars P.U c) P.x (localImage u M q P.U) (mixed P.list n) := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := structureAt c (Parameter.image u M q) p
  let _ := tower c (Parameter.image u M q) p
  let _ := StalkRing.ring (openThick D P.U) P.x
  let _ := structureAt (subScalars P.U c) (localImage u M q P.U) P.x
  have h := Tower.mem_transport P.ideal I (StalkRing.fromOpen S P.U P.x)
    (imageOpen u M q c P.U P.x) P.eq (imageOpen_act u M q c P.U P.x) n v
  refine h.symm.trans ?_
  rw [Tower.powPiece,Equations.ideal,← germIdeal_power P.x (openThick D P.U)]
  exact mem_germIdeal (subScalars P.U c) (localImage u M q P.U) P.x (openThick D P.U) _ v

theorem mem_filtration (v : E u q c p M) (n : ℕ) :
    v ∈ filtration u M q c p I n ↔
      germOpen u M q c p P v ∈ multiples (openThick D P.U) (subScalars P.U c) P.x (localImage u M q P.U) (mixed P.list n) := by
  have h := filtration_open u M q c p P (germOpen u M q c p P v) n
  rwa [germOpen,LinearEquiv.apply_symm_apply] at h

theorem killed_by_filtration (n : ℕ) (v : E u q c p M)
    (h : v ∈ filtration u M q c p I n) :
    toCut (openLift u P.U) q (subScalars P.U c) P.x (localSource (f := f) M P.U) (mixed P.list n) (germOpen u M q c p P v) = 0 :=
  all_multiples (openLift u P.U) (localSource (f := f) M P.U) (subScalars P.U c)
    P.x (mixed P.list n) q ((mem_filtration u M q c p P v n).mp h)

end Oka.Grauert.LocalAdic
