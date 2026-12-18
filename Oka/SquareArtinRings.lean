module

public import Oka.SquareArtinFibre
public import Oka.ArtinSquareCriterion

/-! The order-one comparison identifies both closed-fibre rings, with their nilpotents. -/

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

theorem closed_kernel (y : Y) (z : Fiber f y) :
    let _ := ring D y
    let _ := ring T z.val
    let _ := (alongHom u.σ y z).toAlgebra
    ∀ x : stalk R z.val, Ideal.Quotient.mk (IdealFamily.pulled u (TraceFormal.pointIdeal D y)
      z.val) x = 0 ↔ x ∈ maximal D y • (⊤ : Submodule (stalk S y) (stalk R z.val)) := by
  rcases z with ⟨z,hz⟩
  change f z = y at hz
  subst y
  let _ := ring D (f z)
  let _ := ring T z
  let _ := (pullAt u z).toAlgebra
  intro _ _ _ x
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.smul_top_eq_map]
  rw [IdealFamily.pulled, TraceFormal.pointIdeal, along_point]
  rfl

variable (b : Atlas B)

include b in
theorem rings_of_jets (l : JetTest u u' r sq p z) :
    Function.Bijective (fibreRings u u' r sq p z) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  have e : Function.Bijective (BaseTensor.compare (ringArrow u u' r sq p z)
      (stalk S' p ⧸ maximal D' p ^ 1)) := l 1
  rw [pow_one] at e
  exact BaseTensor.residue_square (ringArrow u u' r sq p z)
    (maximal D (k p)) (maximal D' p) (quotient_test r p b) e
    (Ideal.Quotient.mk (IdealFamily.pulled u (TraceFormal.pointIdeal D (k p))
      (h z.val))).toAddMonoidHom
    (Ideal.Quotient.mk (IdealFamily.pulled u' (TraceFormal.pointIdeal D' p) z.val)).toAddMonoidHom
    (fibreRings u u' r sq p z) (fun _ => rfl)
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
    (closed_kernel u (k p) (onFibre sq p z)) (closed_kernel u' p z)
end Oka.Grauert.BaseSquare
