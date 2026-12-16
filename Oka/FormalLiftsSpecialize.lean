module

public import Oka.FormalLiftsLevel
public import Oka.LocalEstimates

/-! The restriction of a cohomology class commutes with coefficient morphisms. Compatibility holds both at each order and on the inverse system. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)

theorem on_excision (n : ℕ) (v : stalkPiece u M q c p P n) :
    excision u N q c p P a hp n
      (pushMap (openLift u P.U) q (subScalars P.U c) P.x (term u w p P n) v) =
    level u w q c p P n (excision u M q c p P a hp n v) :=
  Canonical.via_natural_map (term u w p P n) (openLift u P.U).σ
    (supported u M p P a hp n) (supported u N p P a hp n) q (subScalars P.U c)
    (fibreInc_closed f P.U P.x) (fibreInc_range f P.U P.x (supported u M p P a hp n))
    (fibreInc_range f P.U P.x (supported u N p P a hp n)) v

theorem natural (n : ℕ) (v : E u q c p M) :
    specialize u N q c p P a hp n (pushMap u q c p w v) =
      level u w q c p P n (specialize u M q c p P a hp n v) := by
  rw [specialize_apply,specialize_apply,germ_open,← on_excision]
  exact congrArg (excision u N q c p P a hp n)
    (toCut_natural (openLift u P.U) q (subScalars P.U c) P.x (cut (f := f) w P.U)
      (Refines.refl (mixed P.list n)) (germOpen u M q c p P v)).symm

omit [T1Space Y] in
theorem natural_point [T2Space Y] (b : Atlas B) (n : ℕ) (v : E u q c p M) :
    toLevel u N q c p a b n (pushMap u q c p w v) =
      level u w q c p (coordinates D b p) n (toLevel u M q c p a b n v) :=
  natural u w q c p (coordinates D b p) a (coordinates_closed D b p) n v
end Oka.Grauert.FormalLifts
