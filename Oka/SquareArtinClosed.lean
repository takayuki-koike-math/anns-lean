module

public import Oka.SquareFlatMatch
public import Oka.SquareFibreTensor
public import Oka.ArtinSquareTest

/-! Artin lifting and surjectivity at the closed fibre use only maps of local rings. -/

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

def ArtinTest : Prop :=
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  ArtinSquare.Lifts (Ringed.scalar r.σ p) (Ringed.scalar η z.val)

include sq r in
theorem closed_ring_onto (l : Function.Surjective (fibreRings u u' r sq p z)) :
    let _ := ring D' p
    let _ := ring T' z.val
    let _ := (alongHom u'.σ p z).toAlgebra
    ∀ y : stalk R' z.val, ∃ x : stalk R (h z.val),
      Ringed.scalar η z.val x - y ∈ maximal D' p • (⊤ : Submodule (stalk S' p) (stalk R' z.val)) := by
  let _ := ring D' p
  let _ := ring T' z.val
  let _ := (alongHom u'.σ p z).toAlgebra
  intro _ _ _ y
  have e : maximal D' p • (⊤ : Submodule (stalk S' p) (stalk R' z.val)) =
      (IdealFamily.pulled u' (TraceFormal.pointIdeal D' p) z.val).restrictScalars (stalk S' p) := by
    rw [Ideal.smul_top_eq_map]
    rcases z with ⟨z,hz⟩
    change g z = p at hz
    subst p
    rw [IdealFamily.pulled, TraceFormal.pointIdeal, along_point]
    rfl
  let _ := ring T (h z.val)
  obtain ⟨x,hx⟩ := l (Ideal.Quotient.mk (IdealFamily.pulled u' (TraceFormal.pointIdeal D' p) z.val) y)
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨t,?_⟩
  rw [e]
  exact Ideal.Quotient.eq.mp hx
end Oka.Grauert.BaseSquare
