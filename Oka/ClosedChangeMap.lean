module

public import Oka.ClosedChangePowers
public import Oka.AdicPresentation

/-! Morphisms between quotient sheaves on the base for an inclusion of ideals of equations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)

theorem kills_ideal (L : SheafOfModules.{0} S) {z : Coeff S ⊤} (hz : z ∈ ideal l) :
    times D L z ≫ Adic.π D L l = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact π_kills D L hx
  | zero => rw [times_zero,zero_comp]
  | add x y _ _ hx hy => rw [times_add,Preadditive.add_comp,hx,hy,add_zero]
  | smul a x _ hx => rw [smul_eq_mul,times_mul,Category.assoc,hx,comp_zero]

variable (D)

theorem descend (v : L ⟶ N') (h : ideal l ≤ ideal m) :
    ∃ e : Adic.cut D L l ⟶ Adic.cut D N' m, Adic.π D L l ≫ e = v ≫ Adic.π D N' m := by
  apply Adic.lift
  intro z hz
  rw [← Category.assoc,Parameter.natural,Category.assoc,
    kills_ideal N' (h (Ideal.subset_span hz)),comp_zero]

def descendMap (v : L ⟶ N') (h : ideal l ≤ ideal m) :
    Adic.cut D L l ⟶ Adic.cut D N' m := (descend D v h).choose

@[reassoc]
theorem descend_commutes (v : L ⟶ N') (h : ideal l ≤ ideal m) :
    Adic.π D L l ≫ descendMap D v h = v ≫ Adic.π D N' m :=
  (descend D v h).choose_spec
end Oka.Grauert.ClosedChange
