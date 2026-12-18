module

public import Oka.SquareFlatLiftTransport
public import Oka.SquareFlatLiftBase
public import Oka.TraceLongModule

/-! Flat base change on derived stalks for coherent coefficients proper on support, without coefficient flatness or restrictions on fibre dimension. -/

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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space X'] [LocallyCompactSpace X'] [SecondCountableTopology X']
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable [T2Space Y'] [LocallyCompactSpace Y'] [SecondCountableTopology Y']
variable (a : Atlas A) (b : Atlas B) (a' : Atlas A') (b' : Atlas B')
variable (hf : ProperSupport f M) (hg : ProperSupport g N)
variable (hM : Coherent R M) (hN : Coherent R' N)
variable (i : Topology.IsClosedEmbedding (onFibre sq p)) (s : Function.Surjective (onFibre sq p))
variable (l : TensorJets u u' r sq v d d' p)

include a b a' b' hf hg hM hN i s l in
theorem factored_stalk (w : AdicFactors r p) (q : ℕ) :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := (Ringed.scalar r.σ p).toAlgebra
  let _ := structureAt c (im u.σ M q) (k p)
  let _ := structureAt c' (im u'.σ N q) p
  let _ := StalkRing.isLocal D' b' p
  let _ := StalkRing.noetherian D' b' p
  let _ := TraceLong.finite u q c (k p) a b hf hM
  let _ := TraceLong.finite u' q c' p a' b' hg hN
  apply (bijective_iff sq v d d' c c' p D D' q hf hg).mpr
  exact FlatLift.bijective (semilinear sq v d d' c c' p hf hg q)
    (TraceLift.levels u q (k p) d b M) (TraceLift.levels u' q p d' b' N)
    (maximal D (k p)) (maximal D' p) (maps_maximal r p) w
    (TraceLift.estimates u q c (k p) d b a hf hM)
    (TraceLift.estimates u' q c' p d' b' a' hg hN)
    (transports u u' r sq v d d' c c' p b' l i s b q hf hg)
    (StalkModule.maximal_ne_top p D' b')

include a b a' b' hf hg hM hN i s l in
theorem flat_base_stalk (hc : (D.map ⊤).comp c = b.scalars) (w : BaseFlat r p) (q : ℕ) :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) :=
  factored_stalk u u' r sq v d d' c c' p a b a' b' hf hg hM hN i s l
    (adic_factors r c p b b' hc w) q
end Oka.Grauert.BaseSquare
