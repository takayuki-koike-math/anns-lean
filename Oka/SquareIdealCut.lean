module

public import Oka.SquareIdealPull
public import Oka.TraceIdealFlat

/-! Induced arrows on quotient coefficients and their cohomology on the ordinary fibres. -/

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

variable (l : IdealOver.Maps κ P Q) (t : Local Q)

def cut : TraceIdeal.cut u d P M ⟶ push η (TraceIdeal.cut u' d' Q N) :=
  IdealOver.descend η d d' v (maps_pulled u u' sq l) _
    ((TraceIdeal.presents d' N (t.pulled u')).kills d')

@[reassoc]
theorem cut_comm :
    TraceIdeal.out u d P M ≫ cut u u' sq v d d' l t =
      v ≫ (direct η).map (TraceIdeal.out u' d' Q N) :=
  IdealOver.comm η d d' v (maps_pulled u u' sq l) _ _

theorem fibre_cut (q : ℕ) (x : target f (k p) M q) :
    fibre sq (cut u u' sq v d d' l t) p q
        (rightMap f (k p) (TraceIdeal.out u d P M) q x) =
      rightMap g p (TraceIdeal.out u' d' Q N) q (fibre sq v p q x) :=
  fibre_natural sq v p q _ _ _ (cut_comm u u' sq v d d' l t) x

theorem derived_cut (q : ℕ) :
    ((direct u.σ).rightDerived q).map (TraceIdeal.out u d P M) ≫
      derived sq (cut u u' sq v d d' l t) d d' q =
    derived sq v d d' q ≫
      (direct κ).map (((direct u'.σ).rightDerived q).map (TraceIdeal.out u' d' Q N)) :=
  derived_natural sq v d d' q _ _ _ (cut_comm u u' sq v d d' l t)
end Oka.Grauert.BaseSquare
