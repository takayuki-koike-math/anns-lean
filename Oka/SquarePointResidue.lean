module

public import Oka.SquarePointTransport
public import Oka.TraceTensorProject

/-! Pointwise comparison over the residue field and finite-length modules on the new base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower RegularSequence StalkRing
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
variable [T2Space Y] [T2Space Y'] (b : Atlas B) (b' : Atlas B')
variable (m : FibreMatch u u' r sq v d d' p b')
variable (k' : FlatAlong u' N p d')
open TraceTensor TraceFormal
open scoped TensorProduct

include b m in
theorem point_residue :
    let _ := ring D (k p)
    let _ := ring D' p
    Function.Bijective (BaseTensor.compare (pointMap u u' r sq v d d' p z)
      (StalkRing.stalk S' p ⧸ maximal D' p)) := by
  let _ := ring D (k p)
  let _ := ring D' p
  exact BaseTensor.quotient_square (pointMap u u' r sq v d d' p z)
    (maximal D (k p)) (maximal D' p) (maps_maximal r p) (residue_onto r p b)
    (TraceTensor.project u (k p) d (onFibre sq p z) (toClosed u d {k p} M))
    (TraceTensor.project u' p d' z (toClosed u' d' {p} N))
    (pointMap u u' r sq (closedMap u u' r sq v d d' p b') d d' p z)
    (fun y => (point_natural u u' r sq v d d' p z _ _ _
      (closed_comm u u' r sq v d d' p b') y).symm)
    (project_onto u (k p) d (onFibre sq p z) (toClosed u d {k p} M))
    (m.stalks z)
    (maximal_kernel u (k p) d (onFibre sq p z) b M)
    (maximal_kernel u' p d' z b' N)

include b m k' in
theorem point_finite (V : ModuleCat.{0} (StalkRing.stalk S' p))
    (j : IsFiniteLength (StalkRing.stalk S' p) V) :
    let _ := ring D (k p)
    let _ := ring D' p
    Function.Bijective (BaseTensor.compare (pointMap u u' r sq v d d' p z) V) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := StalkRing.isLocal D' b' p
  have : Module.Flat (StalkRing.stalk S' p) (pointModule u' p d' z N) :=
    flat_point u' p d' z k'
  have h := point_residue u u' r sq v d d' p z b b' m
  rw [StalkRing.maximal_eq D' b' p] at h
  exact BaseTensor.propagate _ h j
end Oka.Grauert.BaseSquare
