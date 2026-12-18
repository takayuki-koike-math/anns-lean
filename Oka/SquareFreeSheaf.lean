module

public import Oka.SquareFreeFlat
public import Oka.SquareSheafCriteria

/-! Finite flat base change for arbitrary module sheaves with proper support in all degrees. -/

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

variable [T2Space X] [T2Space X'] (b : Atlas B)
variable (hf : ProperSupport f M) (hg : ProperSupport g N)
variable (t : Cartesian sq) (m : ∀ p, FiniteFlatAt r p)

include b hf hg c c' m in
theorem finite_flat_change
    (i : ∀ p, Topology.IsClosedEmbedding (onFibre sq p))
    (s : ∀ p, Function.Surjective (onFibre sq p))
    (l : ∀ p z, PointExtension u u' r sq v d d' p z) (q : ℕ) :
    IsIso (sheafChange sq v d d' q) :=
  (sheafChange_iso sq v d d' c c' D D' q).mpr (fun p =>
    free_stalk u u' r sq v d d' c c' p b hf hg (i p) (s p) (l p)
      ((finite_flat_iff r p b).mp (m p)) q)

include b hf hg c c' m t in
theorem cartesian_flat
    (a : ∀ p z, RingPushout u u' r sq p z)
    (l : ∀ p, ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T))
    (q : ℕ) : IsIso (sheafChange sq v d d' q) :=
  finite_flat_change u u' r sq v d d' c c' b hf hg m (fun p => cartesian_embedding u u' r sq p t)
    (fun p => (cartesian_bijective sq p t).2)
    (fun p z => extension_of_pushout u u' r sq v d d' p z (a p z) (l p z)) q
end Oka.Grauert.BaseSquare
