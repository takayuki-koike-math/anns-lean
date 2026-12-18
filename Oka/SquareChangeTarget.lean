module

public import Oka.SquareChangeStalk
public import Oka.TraceChangePoint

/-! Flatness along the new fibre and transport of the adjacent specialization condition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower TraceChange RegularSequence Stein.Open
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
variable (hr' : Coherent S' (SheafOfModules.unit S'))
variable (fn' : FlatAlong u' N p d')

include hf hg m a' hN hr' fn' in
theorem flat_surjective (x : Good u q (k p) d M) :
    Function.Surjective (baseChange sq v d d' c c' p D D' q) := by
  have t := good_of_match u u' r sq v d d' p b' m q x
  have y := (TraceChange.reduction_iff u' q c' p d' a' b' hg hN hr' fn').mpr t
  exact stalk_surjective u u' r sq v d d' c c' p b' q hf hg m y
    (grauert_on_support u' a' b' hg hN q).1 x

omit [T2Space X] in
include c' hg m a' hN hr' fn' in
theorem target_free (x : Good u q (k p) d M)
    (z : ∀ i, q = i+1 → Good u i (k p) d M) :
    ∃ n, LocalRank.FreeNear (im u'.σ N q) p n := by
  have t := good_of_match u u' r sq v d d' p b' m q x
  exact (TraceChange.free_iff u' q c' p d' a' b' hg hN hr' fn' t).mpr
    (fun i hi => good_of_match u u' r sq v d d' p b' m i (z i hi))
end Oka.Grauert.BaseSquare
