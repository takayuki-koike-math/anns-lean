module

public import Oka.SquareFreePoint

/-! On matching fibres the direct image of the new trace is represented by tensoring with the whole base stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower RegularSequence StalkRing ClosedSupport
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

def scalarArrow (y : baseModule r p) :
    trace f (k p) M ⟶ (directAb (onFibre sq p)).obj (trace g p N) :=
  coefficients sq v p ≫ (directAb (onFibre sq p)).map
    (TraceGerm.scalar u'.σ p N (show stalk S' p from y))

variable (t : Topology.IsInducing (onFibre sq p))

include t in
theorem scalarPoint (a : stalk S' p)
    (w : pointModule u (k p) d (onFibre sq p z) M) :
    TraceOver.directEquiv (onFibre sq p) t z (trace g p N)
      (AbPoint.map (onFibre sq p z) (scalarArrow u u' r sq v p a)
        (TraceTensor.stalk (Fiber f (k p)) d M (onFibre sq p z) w)) =
      TraceTensor.stalk (Fiber g p) d' N z
        (a • pointMap u u' r sq v d d' p z w) := by
  unfold scalarArrow
  rw [AbPoint.comp,TraceOver.direct_natural,coefficients_apply u u' r sq v d d' p z t w,
    point_scalar u' p d' z]

include t in
theorem scalar_represents (s : Function.Surjective (onFibre sq p))
    (l : ∀ z, PointExtension u u' r sq v d d' p z) :
    TraceTensor.Represents u (k p) d (scalarArrow u u' r sq v p) := by
  let _ := ring D (k p)
  intro x
  obtain ⟨z,rfl⟩ := s x
  obtain ⟨e,h⟩ := point_extension u u' r sq v d d' p z (l z)
  let a := TraceOver.directEquiv (onFibre sq p) t z (trace g p N)
  let w := TraceTensor.stalk (Fiber g p) d' N z
  refine ⟨e.trans (w.trans a.symm),fun y b => ?_⟩
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,AddEquiv.symm_apply_eq]
  exact (congrArg w (h y b)).trans (scalarPoint u u' r sq v d d' p z t y b).symm
end Oka.Grauert.BaseSquare
