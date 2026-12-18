module

public import Oka.SquareSheafPull
public import Oka.SquareChangeProper
public import Oka.DegreeGapIsolated

/-! The sheaf base change theorem, including vanishing in adjacent degrees as a sufficient condition. -/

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
variable (m : ∀ p : Y', FibreMatch u u' r sq v d d' p b')
open StalkRing
open scoped TensorProduct
variable [LocallyCompactSpace X'] [SecondCountableTopology X']
variable [LocallyCompactSpace Y'] [SecondCountableTopology Y']
variable (a' : Atlas A') (hN : Coherent R' N)
variable (hr' : Coherent S' (SheafOfModules.unit S'))
variable (fn' : ∀ p : Y', FlatAlong u' N p d')
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (fm : ∀ p : Y', FlatAlong u M (k p) d)

include hf hg m a' hN hr' fn' a b hM hr fm c c'

theorem sheaf_base_change (x : ∀ p : Y', Good u q (k p) d M) :
    IsIso (sheafChange sq v d d' q) :=
  (sheafChange_iso sq v d d' c c' D D' q).mpr fun p =>
    base_change u u' r sq v d d' c c' p b' q hf hg (m p) a' hN hr' (fn' p)
      a b hM hr (fm p) (x p)

def baseIso (x : ∀ p : Y', Good u q (k p) d M) :
    (Ringed.back r.σ).obj (im u.σ M q) ≅ im u'.σ N q :=
  let _ := sheaf_base_change u u' r sq v d d' c c' b' q hf hg m a' hN hr' fn' a b hM hr fm x
  asIso (sheafChange sq v d d' q)

theorem sheaf_gap (t : ∀ p : Y',
    DegreeGap.Vanishes u d (k p) q M ∨ DegreeGap.Vanishes u d (k p) (q+1) M) :
    IsIso (sheafChange sq v d d' q) :=
  sheaf_base_change u u' r sq v d d' c c' b' q hf hg m a' hN hr' fn' a b hM hr fm
    (fun p => (t p).elim (DegreeGap.good u d (k p) q)
      (DegreeGap.previous u c d a b hf hM hr (k p) (fm p) q))

theorem sheaf_separated (t : ∀ p : Y', DegreeGap.Separated u d (k p) M) :
    ∀ i, IsIso (sheafChange sq v d d' i) :=
  fun i => sheaf_gap u u' r sq v d d' c c' b' i hf hg m a' hN hr' fn' a b hM hr fm
    (fun p => t p i)
end Oka.Grauert.BaseSquare
