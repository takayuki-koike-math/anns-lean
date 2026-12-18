module

public import Oka.BaseSquareSwitch

/-! Exchange along a square with coefficients and the comparison in degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)

@[reassoc]
theorem forward_natural (b : N ⟶ N₁) :
    (direct σ).map ((direct η).map b) ≫ forward sq N₁ =
      forward sq N ≫ (direct κ).map ((direct τ).map b) := by
  ext U s
  exact (action_res b (inc sq U.unop) s).symm

def plain : push σ M ⟶ push κ (push τ N) :=
  (direct σ).map v ≫ forward sq N

@[reassoc]
theorem plain_natural (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁)
    (e : a ≫ w = v ≫ (direct η).map b) :
    (direct σ).map a ≫ plain sq w =
      plain sq v ≫ (direct κ).map ((direct τ).map b) := by
  unfold plain
  rw [← Functor.map_comp_assoc,e,Functor.map_comp,Category.assoc,forward_natural,Category.assoc]

def zero : im σ M 0 ⟶ push κ (im τ N 0) :=
  (Grauert.zeroth σ M).hom ≫ plain sq v ≫ (direct κ).map (Grauert.zeroth τ N).inv

@[reassoc]
theorem zeroth_hom (a : M ⟶ M₁) :
    ((direct σ).rightDerived 0).map a ≫ (Grauert.zeroth σ M₁).hom =
      (Grauert.zeroth σ M).hom ≫ (direct σ).map a := by
  rw [← cancel_epi (Grauert.zeroth σ M).inv,Iso.inv_hom_id_assoc,
    ← Category.assoc,Canonical.zeroth_natural a σ,Category.assoc,Iso.inv_hom_id,Category.comp_id]

@[reassoc]
theorem zero_natural (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁)
    (e : a ≫ w = v ≫ (direct η).map b) :
    ((direct σ).rightDerived 0).map a ≫ zero sq w =
      zero sq v ≫ (direct κ).map (((direct τ).rightDerived 0).map b) := by
  unfold zero
  rw [zeroth_hom_assoc,plain_natural_assoc sq v a b w e,
    Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp,
    Canonical.zeroth_natural b τ]
end Oka.Grauert.BaseSquare
