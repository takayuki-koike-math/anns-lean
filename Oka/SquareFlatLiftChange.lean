module

public import Oka.SquareFlatLiftUnit

/-! Flat base change for coherent sheaves proper on their support, in every cohomological degree. -/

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
variable (l : ∀ p, BaseFlat r p)

include a b a' b' hf hM c c' l

include hg hN in
theorem flat_base_change
    (i : ∀ p, Topology.IsClosedEmbedding (onFibre sq p))
    (s : ∀ p, Function.Surjective (onFibre sq p))
    (e : ∀ p, TensorJets u u' r sq v d d' p) (q : ℕ) :
    IsIso (sheafChange sq v d d' q) :=
  factored_change u u' r sq v d d' c c' a b a' b' hf hg hM hN
    (fun p => flat_factors r c p b b' (l p)) i s e q

include t j

include hN in
theorem flat_tensor
    (e : ∀ p, ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T))
    (q : ℕ) : IsIso (sheafChange sq v d d' q) :=
  factored_tensor u u' r sq v d d' c c' a b a' b' hf hM hN t j
    (fun p => flat_factors r c p b b' (l p)) e q

include hrx

/-- Flat base change for coherent sheaves proper on their support. The base change need
not be finite and the original family need not be flat. -/
theorem flat_pull (q : ℕ) : IsIso (pullChange sq d d' q M) :=
  (sheafChange_iso sq (Ringed.unit η M) d d' c c' D D' q).mpr fun p =>
    flat_pull_at u u' r sq d d' c c' p a b a' b' hf hM t hrx (l p) (j p) q

def flatIso (q : ℕ) : (Ringed.back r.σ).obj (im u.σ M q) ≅
    im u'.σ ((Ringed.back η).obj M) q :=
  let _ := flat_pull u u' r sq d d' c c' a b a' b' hf hM t j hrx l q
  asIso (pullChange sq d d' q M)
end Oka.Grauert.BaseSquare
