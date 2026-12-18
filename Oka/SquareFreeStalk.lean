module

public import Oka.SquareFreeTrace
public import Oka.SquareTensorCriteria

/-! Comparison of the actual higher direct image stalks under finite free base extension, assuming proper support only. -/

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
variable (t : Topology.IsClosedEmbedding (onFibre sq p))
variable (s : Function.Surjective (onFibre sq p))

include b hf hg t s in
theorem free_stalk (l : ∀ z, PointExtension u u' r sq v d d' p z)
    (m : FiniteFreeAt r p) (q : ℕ) :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := (Ringed.scalar r.σ p).toAlgebra
  let _ := structureAt c (im u.σ M q) (k p)
  let _ := structureAt c' (im u'.σ N q) p
  apply (bijective_iff sq v d d' c c' p D D' q hf hg).mpr
  obtain ⟨e,he⟩ := free_trace u u' r sq v d d' p t s b l m q
  have h : ⇑(tensorFibre sq v d d' c c' p D D' q hf hg) = ⇑e := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul x y =>
      exact (ChangeScalars.on_tmul (semilinear sq v d d' c c' p hf hg q) x y).trans
        (he x y).symm
  rw [h]
  exact e.bijective
end Oka.Grauert.BaseSquare
