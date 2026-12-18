module

public import Oka.SquareFlatLiftSplit
public import Oka.SquareJetFormula
public import Oka.TraceLiftLevels

/-! The change of compact fibre coordinates on cohomology. -/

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
variable {a m : ℕ}
variable [T2Space X'] (q : ℕ)

abbrev fromLayer (N : SheafOfModules.{0} R') (n : ℕ) :
    (newLayer u u' r sq d' p N n).H q ≃+
      level u' q p d' (pointIdeal D' p) N n :=
  AbOver.fromDirect (onFibre sq p) i s (jetTrace u' d' p N n) q

theorem fromLayer_lower (hm : n ≤ m) (z : (newLayer u u' r sq d' p N m).H q) :
    fromLayer u u' r sq d' p i s q N n
      (Sheaf.H.map (newLower u u' r sq d' p b' N hm) q z) =
    (TraceLift.levels u' q p d' b' N).down hm (fromLayer u u' r sq d' p i s q N m z) := by
  have e := AbOver.fromDirect_formula (onFibre sq p) (𝟙 _) i s q
    (TraceLift.lower u' p d' b' N hm) z
  rw [Category.id_comp] at e
  exact e

include d b' l in
theorem fromLayer_coeff (n : ℕ) (t : stalk S' p) (x : H u.σ (k p) M q) :
    fromLayer u u' r sq d' p i s q N n
      (Sheaf.H.map (jetCoefficient u u' r sq v d' p n (jetMk r p n t)) q x) =
    (TraceLift.levels u' q p d' b' N).send n
      (t • (show H u'.σ p N q from fibre sq v p q x)) := by
  rw [jet_mk u u' r sq v d d' p b' l i s]
  exact jetArrow_formula u u' r sq v d' p i s q n t x
end Oka.Grauert.BaseSquare
