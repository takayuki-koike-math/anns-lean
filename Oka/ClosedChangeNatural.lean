module

public import Oka.ClosedChangeMap

/-! Naturality in the coefficient sheaf and the defining ideal, including independence of generators. -/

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

theorem natural (v : M ⟶ N) (h : ideal l ≤ ideal m) :
    descendMap D (((direct u.σ).rightDerived q).map v) h ≫ comparison u q N m =
      comparison u q M l ≫ ((direct u.σ).rightDerived q).map (Adic.factor u v h) := by
  rw [← cancel_epi (Adic.π D (Parameter.image u M q) l),descend_commutes_assoc,
    factor,← Category.assoc,factor,res,res,← Functor.map_comp,← Functor.map_comp,out_factor]

variable (D) in
theorem descend_id (h : ideal l ≤ ideal l) :
    descendMap D (𝟙 L) h = 𝟙 _ := by
  rw [← cancel_epi (Adic.π D L l),descend_commutes,Category.id_comp,Category.comp_id]

variable (D) in
theorem descend_comp {P : SheafOfModules.{0} S} {r : List (Coeff S ⊤)}
    (v : L ⟶ N') (w : N' ⟶ P) (h : ideal l ≤ ideal m) (i : ideal m ≤ ideal r) :
    descendMap D v h ≫ descendMap D w i = descendMap D (v ≫ w) (h.trans i) := by
  rw [← cancel_epi (Adic.π D L l),descend_commutes_assoc,descend_commutes,descend_commutes,
    Category.assoc]

variable (D) in
def changeList (L : SheafOfModules.{0} S) (h : ideal l = ideal m) :
    Adic.cut D L l ≅ Adic.cut D L m where
  hom := descendMap D (𝟙 L) h.le
  inv := descendMap D (𝟙 L) h.ge
  hom_inv_id := by rw [descend_comp,Category.id_comp,descend_id]
  inv_hom_id := by rw [descend_comp,Category.id_comp,descend_id]

theorem independent (M : SheafOfModules.{0} R) (h : ideal l = ideal m) :
    (changeList D (Parameter.image u M q) h).hom ≫ comparison u q M m =
      comparison u q M l ≫ ((direct u.σ).rightDerived q).map (presentation u M h).hom := by
  have t := natural u q (𝟙 M) h.le
  rw [CategoryTheory.Functor.map_id] at t
  exact t
end Oka.Grauert.ClosedChange
