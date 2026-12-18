module

public import Oka.SquareArtinRings

/-! The local Artin and infinitesimal criteria are equivalent on a fibre. -/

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

variable (a : Atlas A) (b : Atlas B) (b' : Atlas B')

include b' in
theorem unique_of_jet (l : JetTest u u' r sq p z) :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := ring T (h z.val)
    let _ := ring T' z.val
    let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
        alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
    let _ := (alongHom u'.σ p z).toAlgebra
    ArtinSquare.UniqueLifts (Ringed.scalar r.σ p) (Ringed.scalar η z.val) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  let _ := StalkRing.isLocal D' b' p
  intro _ _ _ _ _ _
  apply ArtinSquare.unique_of_jets (Ringed.scalar η z.val) (ringArrow u u' r sq p z)
    (fun _ => rfl)
  intro n
  rw [← maximal_eq D' b' p]
  exact l n

include b b' in
theorem artin_of_jets (l : JetSquare u u' r sq p) : ArtinFibre u u' r sq p := by
  refine ⟨l.points,fun z => (rings_of_jets u u' r sq p z b (l.jets z)).2,fun z => ?_⟩
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  exact ArtinSquare.UniqueLifts.lifts (Ringed.scalar η z.val)
    (unique_of_jet u u' r sq p z b' (l.jets z))

include a b b' in
theorem artin_iff_jets : ArtinFibre u u' r sq p ↔ JetSquare u u' r sq p :=
  ⟨jets_of_artin u u' r sq p a b b', artin_of_jets u u' r sq p b b'⟩
end Oka.Grauert.BaseSquare
