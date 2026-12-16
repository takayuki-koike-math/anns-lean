module

public import Oka.AdicUniversal

/-! The ideal acts functorially by inclusions. Changes of generators are canonical isomorphisms satisfying the cocycle law. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk

variable {l m r : List (Coeff S ⊤)}


theorem exists_factor (a : M ⟶ N) (h : ideal l ≤ ideal m) :
    ∃! b : Q u M l ⟶ Q u N m, out u M l ≫ b = a ≫ out u N m := by
  apply (universal u _).mp
  intro z hz
  rw [← Category.assoc,Parameter.natural,Category.assoc,ideal_kills u N (h hz),comp_zero]

def factor (a : M ⟶ N) (h : ideal l ≤ ideal m) : Q u M l ⟶ Q u N m :=
  (exists_factor u a h).exists.choose

@[reassoc]
theorem out_factor (a : M ⟶ N) (h : ideal l ≤ ideal m) :
    out u M l ≫ factor u a h = a ≫ out u N m :=
  (exists_factor u a h).exists.choose_spec

theorem factor_comp {P : SheafOfModules.{0} R} (a : M ⟶ N) (b : N ⟶ P)
    (h : ideal l ≤ ideal m) (i : ideal m ≤ ideal r) :
    factor u a h ≫ factor u b i = factor u (a ≫ b) (h.trans i) := by
  rw [← cancel_epi (out u M l),out_factor_assoc,out_factor,out_factor,Category.assoc]

theorem factor_id (M : SheafOfModules.{0} R) (h : ideal l ≤ ideal l) :
    factor u (𝟙 M) h = 𝟙 _ := by
  rw [← cancel_epi (out u M l),out_factor,Category.id_comp,Category.comp_id]

theorem factor_eq_arrow (a : M ⟶ N) (h : ideal l ≤ ideal m) (e : Refines l m) :
    factor u a h = arrow u a e := by
  rw [← cancel_epi (out u M l),out_factor,out_arrow]

def presentation (M : SheafOfModules.{0} R) (h : ideal l = ideal m) : Q u M l ≅ Q u M m where
  hom := factor u (𝟙 M) h.le
  inv := factor u (𝟙 M) h.ge
  hom_inv_id := by rw [factor_comp,Category.id_comp,factor_id]
  inv_hom_id := by rw [factor_comp,Category.id_comp,factor_id]

theorem out_presentation (M : SheafOfModules.{0} R) (h : ideal l = ideal m) :
    out u M l ≫ (presentation u M h).hom = out u M m := by
  rw [presentation,out_factor,Category.id_comp]

theorem presentation_trans (M : SheafOfModules.{0} R) (h : ideal l = ideal m) (i : ideal m = ideal r) :
    presentation u M h ≪≫ presentation u M i = presentation u M (h.trans i) := by
  apply Iso.ext
  change factor u (𝟙 M) h.le ≫ factor u (𝟙 M) i.le = _
  rw [factor_comp,Category.id_comp]
  rfl
end Oka.Grauert.Adic
