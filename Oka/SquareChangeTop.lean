module

public import Oka.SquareChangeStalk
public import Oka.TopTraceMixed

/-! At the cohomological bound, reduction is automatic on the new side. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower TraceChange RegularSequence Stein.Open CohomologicalDimension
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
variable [T2Space Y'] (b' : Atlas B')
variable [T2Space X] [T2Space X'] (q : ℕ)
variable (hf : ProperSupport f M) (hg : ProperSupport g N)
variable (m : FibreMatch u u' r sq v d d' p b')
open StalkRing
open scoped TensorProduct
variable [LocallyCompactSpace X'] [SecondCountableTopology X']
variable [LocallyCompactSpace Y'] [SecondCountableTopology Y']
variable (a' : Atlas A') (hN : Coherent R' N)
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hM : Coherent R M)

include a' hN hg in
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include b' c' in
theorem reduces_of_bound (t : relative N p a' hg ≤ q) :
    Reduces u'.σ p q (maximal D' p) (toClosed u' d' {p} N) := by
  have e := TopTrace.reduces u' q c' p d' a' b' hg hN (TraceFormal.point_local D' b' p)
    ((relative_le u' N q p a' b' hg).mp t)
  exact (show TraceFormal.pointIdeal D' p p = maximal D' p from along_point p D') ▸ e

omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include m hf hg a' hN in
theorem surjective_of_bound (t : relative N p a' hg ≤ q) (x : Good u q (k p) d M) :
    Function.Surjective (baseChange sq v d d' c c' p D D' q) :=
  stalk_surjective u u' r sq v d d' c c' p b' q hf hg m
    (reduces_of_bound u' d' c' p b' q hg a' hN t) (grauert_on_support u' a' b' hg hN q).1 x

include hf hg m a' hN a b hM

theorem top_surjective (s : relative M (k p) a hf ≤ q) (t : relative N p a' hg ≤ q) :
    Function.Surjective (baseChange sq v d d' c c' p D D' q) :=
  surjective_of_bound u u' r sq v d d' c c' p b' q hf hg m a' hN t
    (reduces_of_bound u d c (k p) b q hf a hM s).1

theorem top_bijective (s : relative M (k p) a hf ≤ q) (t : relative N p a' hg ≤ q)
    (e : LocalRank.FreeAt c' (im u'.σ N q) p) :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) :=
  stalk_bijective u u' r sq v d d' c c' p b' q hf hg m b
    (reduces_of_bound u' d' c' p b' q hg a' hN t) (grauert_on_support u' a' b' hg hN q).1
    (grauert_on_support u a b hf hM q).1 (reduces_of_bound u d c (k p) b q hf a hM s) e
end Oka.Grauert.BaseSquare
