module

public import Oka.SquareClosedMap

/-! If the two closed fibres are identified and the comparison of the coefficients on them is invertible, the specialization test passes to the new base. -/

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

variable [T2Space Y'] [T2Space X'] (b' : Atlas B')
variable (t : Topology.IsClosedEmbedding (onFibre sq p)) (s : Function.Surjective (onFibre sq p))
variable (a : IsIso (coefficients sq (closedMap u u' r sq v d d' p b') p))

include a t s in
theorem closed_bijective (q : ℕ) :
    Function.Bijective (onClosed u u' r sq v d d' p b' q) := by
  let i := onFibre sq p
  let w := coefficients sq (closedMap u u' r sq v d d' p b') p
  let _ := ClosedSupport.full t
  let _ := ClosedSupport.faithful t
  have : IsIso (AbOver.adjoint i w) := by
    change IsIso ((ClosedSupport.inverseImage i).map w ≫ (ClosedSupport.adjunction i).counit.app _)
    infer_instance
  exact AbOver.homeomorph i w t s q

include a t s in
theorem good_of_closed (q : ℕ) (h : TraceChange.Good u q (k p) d M) :
    TraceChange.Good u' q p d' N :=
  good u u' r sq v d d' p b' q (closed_bijective u u' r sq v d d' p b' t s a q).2 h
end Oka.Grauert.BaseSquare
