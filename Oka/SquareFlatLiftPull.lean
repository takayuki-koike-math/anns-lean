module

public import Oka.SquareFlatLiftSheaf

/-! Sheaf-level flat base change using infinitesimal ring comparisons or Artin test maps. -/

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

variable (hc : (D.map ⊤).comp c = b.scalars) (l : ∀ p, BaseFlat r p)
include a b a' b' hf hM c c' hc l t hrx

include j in
theorem flat_pull_of_scalars (q : ℕ) : IsIso (pullChange sq d d' q M) :=
  factored_pull u u' r sq d d' c c' a b a' b' hf hM t j hrx
    (fun p => adic_factors r c p b b' hc (l p)) q

theorem flat_artin_of_scalars
    (z : ∀ p x, Function.Surjective (fibreRings u u' r sq p x) ∧ ArtinTest u u' r sq p x)
    (q : ℕ) : IsIso (pullChange sq d d' q M) :=
  flat_pull_of_scalars u u' r sq d d' c c' a b a' b' hf hM t
    (fun p => ((cartesian_jets_iff u u' r sq p t a b b').mpr (z p)).jets) hrx hc l q
end Oka.Grauert.BaseSquare
