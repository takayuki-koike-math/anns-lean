module

public import Oka.SquareArtinCartesian
public import Oka.SquareArtinPushout

/-! On a topologically cartesian square the jet criterion reduces to conditions on local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower RegularSequence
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
variable (z : Fiber g p)
open TraceTensor StalkRing
open scoped TensorProduct

variable (t : Cartesian sq)

include t in
theorem cartesian_pushout (l : ∀ z, RingPushout u u' r sq p z) : JetSquare u u' r sq p :=
  jets_of_pushout u u' r sq p (cartesian_bijective sq p t) l

include t in
theorem cartesian_quotient (l : ∀ z, QuotientRings u u' r sq p z) : JetSquare u u' r sq p :=
  jets_of_quotient u u' r sq p (cartesian_bijective sq p t) l

include t in
theorem cartesian_jets_iff (a : Atlas A) (b : Atlas B) (b' : Atlas B') :
    JetSquare u u' r sq p ↔ ∀ z, Function.Surjective (fibreRings u u' r sq p z) ∧
      ArtinTest u u' r sq p z := by
  rw [← artin_iff_jets u u' r sq p a b b']
  exact ⟨fun m z => ⟨m.onto z,m.lifts z⟩,fun h => ⟨cartesian_bijective sq p t,
    fun z => (h z).1,fun z => (h z).2⟩⟩
end Oka.Grauert.BaseSquare
