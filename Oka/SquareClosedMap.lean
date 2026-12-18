module

public import Oka.SquareClosedIdeals

/-! Map on actual closed-fibre coefficients and transfer of the specialization test. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower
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
variable {K : Grauert.Map B' B k} (r : Layers.Lift D' D K)
variable (sq : BaseSquare.Commutes u.σ u'.σ η r.σ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')
variable {P P₁ : Ideals S} {Q Q₁ : Ideals S'}

variable [T2Space Y'] (b' : Atlas B')

def closedMap : closedCoefficients u d {k p} M ⟶ push η (closedCoefficients u' d' {p} N) :=
  cut u u' sq v d d' (maps_point r p) (TraceFormal.point_local D' b' p)

@[reassoc]
theorem closed_comm :
    toClosed u d {k p} M ≫ closedMap u u' r sq v d d' p b' =
      v ≫ (direct η).map (toClosed u' d' {p} N) :=
  cut_comm u u' sq v d d' _ _

abbrev onClosed (q : ℕ) :=
  fibre sq (closedMap u u' r sq v d d' p b') p q

theorem specialize (q : ℕ) (x : target f (k p) M q) :
    onClosed u u' r sq v d d' p b' q (TraceChange.specialize u q (k p) d M x) =
      TraceChange.specialize u' q p d' N (fibre sq v p q x) :=
  fibre_natural sq v p q _ _ _ (closed_comm u u' r sq v d d' p b') x

theorem good (q : ℕ) (j : Function.Surjective (onClosed u u' r sq v d d' p b' q))
    (a : TraceChange.Good u q (k p) d M) : TraceChange.Good u' q p d' N := by
  intro y
  obtain ⟨x,rfl⟩ := j y
  obtain ⟨z,rfl⟩ := a x
  exact ⟨fibre sq v p q z,(specialize u u' r sq v d d' p b' q z).symm⟩
end Oka.Grauert.BaseSquare
