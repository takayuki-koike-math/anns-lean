module

public import Oka.FormalComparisonRestriction
public import Oka.FormalLiftsSpecialize

/-! A representative at output order n computes the n-th component of the formal-functions map, including after shrinking to a chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
section
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y) (I : Ideal (stalk S p))
variable {K L J : SheafOfModules.{0} S} (e : K ⟶ L) (d : L ⟶ J)

theorem piece {z : complete c K p D I} {n : ℕ} {v : G c K p}
    (h : Represents D c p I K z n v) (l : List (Coeff S ⊤)) (he : germIdeal p l = I) :
    (completeEquiv c K p D l I he z).val n = Submodule.Quotient.mk v := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := structureAt c K p
  let _ := StalkModule.tower c K p
  have hx : AdicCompletion.eval I (G c K p) n z = Submodule.Quotient.mk v := h
  change Tower.reduceEquiv I (fun j => multiples D c p K (mixed l j))
    (powers_eq c K p D l I he) n (AdicCompletion.eval I (G c K p) n z) = _
  rw [hx,Tower.reduceEquiv_mk]
end

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)
variable (M)

theorem local_rep {z : completion u M q c p I} {n : ℕ} {v : E u q c p M}
    (h : Represents D c p I (Parameter.image u M q) z n v) :
    (LocalAdic.model u M q c p P z).val n = Submodule.Quotient.mk (germOpen u M q c p P v) := by
  have k := restrict_rep (openThick D P.U) (subScalars P.U c) P.x P.ideal D c p I
    (StalkRing.fromOpen S P.U P.x) (imageOpen u M q c P.U P.x) P.eq
    (imageOpen_act u M q c P.U P.x) h
  exact piece _ _ _ _ k P.list rfl

variable [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)
theorem on_rep {z : completion u M q c p I} {n : ℕ} {v : E u q c p M}
    (h : Represents D c p I (Parameter.image u M q) z n v) :
    (onFibre u M q c p P a hp z).val n = specialize u M q c p P a hp n v := by
  rw [specialize_apply]
  apply congrArg (excision u M q c p P a hp n)
  change Adic.compare (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c)
    P.x (mixed P.list n) ((LocalAdic.model u M q c p P z).val n) = _
  rw [local_rep u M q c p P h,compare_mk]
end Oka.Grauert.FormalComparison
