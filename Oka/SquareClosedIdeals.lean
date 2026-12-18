module

public import Oka.SquareIdealPowers
public import Oka.IdealSubspaceCoefficients
public import Oka.TraceFormalPoint

/-! Analytic base maps respect vanishing ideals, maximal ideals and residue fields. -/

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

theorem maps_along {E : Set Y} {E' : Set Y'} (m : Set.MapsTo k E' E) :
    IdealOver.Maps r.σ (Components.along D E) (Components.along D' E') := by
  rintro y _ ⟨U,hy,s,hs,rfl⟩
  refine ⟨pre k U,hy,pull r.σ U s,?_,(Ringed.scalar_germ r.σ y hy s).symm⟩
  intro x hx
  rw [r.square,K.ev]
  exact hs _ (m hx)

theorem maps_point :
    IdealOver.Maps r.σ (TraceFormal.pointIdeal D (k p)) (TraceFormal.pointIdeal D' p) :=
  maps_along r (by rintro x (rfl : x = p); exact Set.mem_singleton _)

theorem maps_maximal (z : StalkRing.stalk S (k p)) (hz : z ∈ StalkRing.maximal D (k p)) :
    Ringed.scalar r.σ p z ∈ StalkRing.maximal D' p := by
  change RegularSequence.pullAt r p z ∈ StalkRing.maximal D' p
  rw [StalkRing.mem_maximal,RegularSequence.eval_pullAt]
  exact hz

theorem residue_onto (b : Atlas B) (s : StalkRing.stalk S' p) :
    ∃ z, s - Ringed.scalar r.σ p z ∈ StalkRing.maximal D' p := by
  obtain ⟨z,hz⟩ := StalkRing.eval_surjective D b (k p) (StalkRing.eval D' p s)
  refine ⟨z,?_⟩
  change s - RegularSequence.pullAt r p z ∈ StalkRing.maximal D' p
  rw [StalkRing.mem_maximal,map_sub,RegularSequence.eval_pullAt,hz,sub_self]
end Oka.Grauert.BaseSquare
