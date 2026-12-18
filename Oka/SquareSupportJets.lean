module

public import Oka.SquareSupportFree
public import Oka.SquareArtinCartesianChange

/-! A single specialization in the original family and properness only on its closed support suffice for sheaf base change under the local jet test. -/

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
variable (hrx : Coherent R' (SheafOfModules.unit R'))
variable (i : IsProperMap f) (t : Cartesian sq)

variable (l : ∀ p z, JetTest u u' r sq p z)

omit [T2Space X] [T2Space X'] [LocallyCompactSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X'] [SecondCountableTopology X'] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [LocallyCompactSpace Y'] [SecondCountableTopology Y'] in
include b b' t l in
theorem cartesian_match
    (e : ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T)) :
    FibreMatch u u' r sq v d d' p b' :=
  ⟨cartesian_embedding u u' r sq p t, (cartesian_bijective sq p t).2,
   fun z => closed_of_jets u u' r sq v d d' p z b b' (l p z) (e z)⟩

include a' hr' a b hM hr fm c c' b' t l hf

include hN in
theorem supported_tensor
    (e : ∀ p, ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T))
    (x : ∀ p, Good u q (k p) d M) :
    IsIso (sheafChange sq v d d' q) :=
  sheaf_base_change u u' r sq v d d' c c' b' q hf
    (cartesian_tensor sq v d d' T T' t hf (fun p z => (e p z).2))
    (fun p => cartesian_match u u' r sq v d d' p b' b t l (e p)) a' hN hr'
    (fun p => flat_of_tests u u' r sq v d d' p a' b' hN.1 (fm p) (l p) (e p))
    a b hM hr fm x

include hrx in
theorem supported_pull (x : ∀ p, Good u q (k p) d M) :
    IsIso (pullChange sq d d' q M) :=
  supported_tensor u u' r sq (Ringed.unit η M) d d' c c' b' q hf a'
    (Ringed.back_coherent η d d' T' T hM hrx) hr' a b hM hr fm t l
    (fun _ z => Ringed.unit_tensor η d d' z.val M T' T) x
end Oka.Grauert.BaseSquare
