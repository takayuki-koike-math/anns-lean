module

public import Oka.SquareFlatModule
public import Oka.FlatnessLocal

/-! Fibrewise flatness of the new family from finite-order ring comparisons. -/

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

variable (a' : Atlas A') (b' : Atlas B')
variable (hn : N.IsFiniteType) (fm : FlatAlong u M (k p) d)

include v sq r a' b' hn fm in
theorem flat_of_tests
    (l : ∀ z : Fiber g p, JetTest u u' r sq p z)
    (t : ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T)) :
    FlatAlong u' N p d' := by
  intro y hy
  change g y = p at hy
  subst p
  let z : Fiber g (g y) := ⟨y,rfl⟩
  let _ := ring D (k (g y))
  let _ := ring D' (g y)
  let _ := ring T' y
  let _ := StalkRing.isLocal D' b' (g y)
  let _ := StalkRing.isLocal T' a' y
  let _ := StalkRing.noetherian D' b' (g y)
  let _ := StalkRing.noetherian T' a' y
  let _ := (pullAt u' y).toAlgebra
  let _ := structureAt d' N y
  let _ := Module.compHom (G d' N y) (pullAt u' y)
  let _ := IsScalarTower.of_compHom (stalk S' (g y)) (stalk R' y) (G d' N y)
  let _ : IsLocalHom (algebraMap (stalk S' (g y)) (stalk R' y)) := Flatness.local_hom u' y a' b'
  let _ := StalkModule.finite d' N y hn
  have : Module.Flat (stalk S (k (g y))) (pointModule u (k (g y)) d (onFibre sq (g y) z) M) :=
    flat_point u (k (g y)) d _ fm
  apply BaseTensor.flat_of_jets (N := G d' N y)
    (pointMap u u' r sq v d d' (g y) z) (stalk R' y)
  intro n
  rw [← maximal_eq D' b' (g y)]
  exact moduleTest u u' r sq v d d' (g y) z _ (l z n) (t z)
end Oka.Grauert.BaseSquare
