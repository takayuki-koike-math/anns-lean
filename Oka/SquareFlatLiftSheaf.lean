module

public import Oka.SquareFlatLiftFibre
public import Oka.SquareSupportJets

/-! From finite-order factorizations on the base to the actual sheaf comparison map on every higher direct image. -/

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
variable (t : Cartesian sq) (j : ∀ p z, JetTest u u' r sq p z)
variable (hrx : Coherent R' (SheafOfModules.unit R'))
variable (w : ∀ p : Y', AdicFactors r p)

include a b a' b' hf hM c c' w

include hg hN in
theorem factored_change
    (i : ∀ p, Topology.IsClosedEmbedding (onFibre sq p))
    (s : ∀ p, Function.Surjective (onFibre sq p))
    (l : ∀ p, TensorJets u u' r sq v d d' p) (q : ℕ) :
    IsIso (sheafChange sq v d d' q) :=
  (sheafChange_iso sq v d d' c c' D D' q).mpr (fun p =>
    factored_stalk u u' r sq v d d' c c' p a b a' b' hf hg hM hN (i p) (s p) (l p) (w p) q)

include t j

include hN in
theorem factored_tensor
    (e : ∀ p, ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T))
    (q : ℕ) : IsIso (sheafChange sq v d d' q) :=
  factored_change u u' r sq v d d' c c' a b a' b' hf
    (cartesian_tensor sq v d d' T T' t hf (fun p z => (e p z).2)) hM hN w
    (fun p => cartesian_embedding u u' r sq p t) (fun p => (cartesian_bijective sq p t).2)
    (fun p => tensor_jets u u' r sq v d d' p (j p) (e p)) q

include hrx in
theorem factored_pull (q : ℕ) : IsIso (pullChange sq d d' q M) :=
  factored_tensor u u' r sq (Ringed.unit η M) d d' c c' a b a' b' hf hM
    (Ringed.back_coherent η d d' T' T hM hrx) t j w
    (fun _ z => Ringed.unit_tensor η d d' z.val M T' T) q
end Oka.Grauert.BaseSquare
