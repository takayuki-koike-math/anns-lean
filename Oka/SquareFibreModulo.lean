module

public import Oka.SquareFibreMatch
public import Oka.IdealOverTest

/-! A fibre criterion stated entirely on the original stalks of the two modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower Ringed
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

/-- The two stalk tests modulo the pulled maximal ideals at a fixed fibre. -/
def MatchesModulo : Prop :=
  ∀ z : Fiber g p, IdealOver.Modulo η d d' z.val v
    (IdealFamily.pulled u (TraceFormal.pointIdeal D (k p))) (IdealFamily.pulled u' (TraceFormal.pointIdeal D' p))

variable [T2Space Y] (b : Atlas B)

include b in
theorem matches_iff :
    (∀ z : Fiber g p, Function.Bijective
      (stalkMap η d d' z.val (closedMap u u' r sq v d d' p b'))) ↔
      MatchesModulo (k := k) u u' v d d' p := by
  exact forall_congr' fun z : Fiber g p =>
    IdealOver.bijective_iff η d d' z.val v _ _ _ (closed_comm u u' r sq v d d' p b')
      (TraceIdeal.presents d M ((TraceFormal.point_local D b (k p)).pulled u))
      (TraceIdeal.presents d' N ((TraceFormal.point_local D' b' p).pulled u'))

include b in
theorem match_of_modulo (t : Topology.IsClosedEmbedding (onFibre sq p))
    (s : Function.Surjective (onFibre sq p)) (e : MatchesModulo (k := k) u u' v d d' p) :
    FibreMatch u u' r sq v d d' p b' :=
  ⟨t,s,(matches_iff u u' r sq v d d' p b' b).mpr e⟩

include b in
theorem match_of_proper [T2Space X] (hg : IsProperMap g)
    (t : Function.Bijective (onFibre sq p)) (e : MatchesModulo (k := k) u u' v d d' p) :
    FibreMatch u u' r sq v d d' p b' :=
  BaseSquare.of_proper u u' r sq v d d' p b' hg t
    ((matches_iff u u' r sq v d d' p b' b).mpr e)
end Oka.Grauert.BaseSquare
