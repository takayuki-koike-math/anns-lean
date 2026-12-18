module

public import Oka.SquareFlatLiftStalks

/-! Reduction in order agrees with direct image of the natural transition, including arbitrary choices of scalar representatives. -/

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

abbrev newLayer (N : SheafOfModules.{0} R') (n : ℕ) :=
  (directAb (onFibre sq p)).obj (jetTrace u' d' p N n)

abbrev newLower (N : SheafOfModules.{0} R') {n m : ℕ} (e : n ≤ m) :
    newLayer u u' r sq d' p N m ⟶ newLayer u u' r sq d' p N n :=
  (directAb (onFibre sq p)).map (TraceLift.lower u' p d' b' N e)

include b' l i s in
theorem jet_family (q n : ℕ) :
    let _ := ring D (k p)
    FibreTensor.Stalks (TraceTensor.action u.σ (k p) D d M q)
      (jetCoefficient u u' r sq v d' p n) := by
  let _ := ring D (k p)
  exact jet_stalks u u' r sq v d d' p b' l i s n

theorem arrow_lower {n m : ℕ} (e : n ≤ m) (a : stalk S' p) :
    jetArrow u u' r sq v d' p m a ≫ newLower u u' r sq d' p b' N e =
      jetArrow u u' r sq v d' p n a := by
  unfold jetArrow newLower
  rw [Category.assoc,← Functor.map_comp,Category.assoc]
  exact congrArg (fun w => coefficients sq v p ≫ (directAb (onFibre sq p)).map
    (TraceGerm.scalar u'.σ p N a ≫ w)) (TraceLift.reduce_lower u' p d' b' N e)

include b' l i s in
theorem jet_lower {n m : ℕ} (e : n ≤ m) (a : stalk S' p) :
    jetCoefficient u u' r sq v d' p m (jetMk r p m a) ≫ newLower u u' r sq d' p b' N e =
      jetCoefficient u u' r sq v d' p n (jetMk r p n a) := by
  rw [jet_mk u u' r sq v d d' p b' l i s,jet_mk u u' r sq v d d' p b' l i s]
  exact arrow_lower u u' r sq v d' p b' e a
end Oka.Grauert.BaseSquare
