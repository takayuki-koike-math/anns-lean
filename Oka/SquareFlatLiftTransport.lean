module

public import Oka.SquareFlatLiftSum
public import Oka.FlatLiftComparison
public import Oka.SquareTensorCriteria

/-! Compatibility of finite transport with the semilinear coefficient morphism. -/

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
variable [T2Space Y'] (b' : Atlas B') (l : TensorJets u u' r sq v d d' p)
variable (i : Topology.IsClosedEmbedding (onFibre sq p)) (s : Function.Surjective (onFibre sq p))
open TraceFormal
variable [T2Space Y] (b : Atlas B)
variable {a m : ℕ}
variable [T2Space X'] (q : ℕ)
variable [T2Space X] (hf : ProperSupport f M) (hg : ProperSupport g N)

include l i s in
theorem transports :
    let _ := ring D (k p)
    let _ := ring D' p
    FlatLift.Transports (semilinear sq v d d' c c' p hf hg q)
      (TraceLift.levels u q (k p) d b M) (TraceLift.levels u' q p d' b' N)
      (maximal D (k p)) (maximal D' p) := by
  let _ := ring D (k p)
  let _ := ring D' p
  intro _ _ n a m ha hm w
  obtain ⟨α,β,e,e',e''⟩ := split_layers u u' r sq v d d' p b' l i s b ha hm w
  exact ⟨fun j => viaDeep u u' r sq d d' p b' i s b q (α j),
    fun j => viaShort u u' r sq d d' p b' i s b q (β j),
    fun j t x => viaDeep_apply u u' r sq v d d' p b' l i s b q (α j) t
      (w.weight j t) (e j t) x,
    fun j x => viaShort_apply u u' r sq v d d' p b' l i s b q (β j) (w.coeff j) (e' j) x,
    viaSum u u' r sq d d' p b' i s b q ha hm α β e''⟩
end Oka.Grauert.BaseSquare
