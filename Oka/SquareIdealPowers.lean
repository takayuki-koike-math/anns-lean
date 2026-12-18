module

public import Oka.SquareIdealCut
public import Oka.TraceTowerLevels

/-! Functoriality on all infinitesimal thickenings, with no flatness or finiteness assumptions on coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {A : Functions X} {A' : Functions X'} {B : Functions Y} {B' : Functions Y'}
variable {T : Thickening R A} {D : Thickening S B} {T' : Thickening R' A'} {D' : Thickening S' B'}
variable {F : Grauert.Map A B f} {F' : Grauert.Map A' B' g}
variable (u : Layers.Lift T D F) (u' : Layers.Lift T' D' F')
variable {η : Ringed.Arrow R' R h}
variable {κ : Ringed.Arrow S' S k} (sq : BaseSquare.Commutes u.σ u'.σ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')
variable {P P₁ : Ideals S} {Q Q₁ : Ideals S'}

variable (l : IdealOver.Maps κ P Q) (t : Local Q) (s : Local P)
variable {i j : ℕ} (e : i ≤ j)

def levelMap (n : ℕ) :
    TraceTower.piece u d P M n ⟶ push η (TraceTower.piece u' d' Q N n) :=
  cut u u' sq v d d' (IdealOver.power κ D' D P Q l n) (t.pow D' n)

@[reassoc]
theorem level_comm (n : ℕ) :
    TraceTower.π u d P M n ≫ levelMap u u' sq v d d' l t n =
      v ≫ (direct η).map (TraceTower.π u' d' Q N n) :=
  cut_comm u u' sq v d d' _ _

@[reassoc]
theorem level_down :
    TraceTower.transition u d M s e ≫ levelMap u u' sq v d d' l t i =
      levelMap u u' sq v d d' l t j ≫ (direct η).map (TraceTower.transition u' d' N t e) := by
  rw [← cancel_epi (TraceTower.π u d P M j),TraceTower.project_assoc,level_comm,
    level_comm_assoc,← Functor.map_comp,TraceTower.project]

theorem fibre_down (q : ℕ) (x : TraceTower.level u q (k p) d P M j) :
    fibre sq (levelMap u u' sq v d d' l t i) p q (TraceTower.down u q (k p) d M s e x) =
      TraceTower.down u' q p d' N t e (fibre sq (levelMap u u' sq v d d' l t j) p q x) :=
  fibre_natural sq _ p q _ _ _ (level_down u u' sq v d d' l t s e) x
end Oka.Grauert.BaseSquare
