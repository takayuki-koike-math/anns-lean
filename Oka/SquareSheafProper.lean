module

public import Oka.SquareSheafFlat

/-! Testing the canonical pullback base change by points and the local rings of the closed fibres. -/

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

/-- The geometric tests concern points and the local rings modulo the fibre ideals.
No pullback of a sheaf of modules or cohomology occurs in these tests. -/
structure FibreSquare : Prop where
  points : Function.Bijective (onFibre sq p)
  rings : ∀ z, Function.Bijective (fibreRings u u' r sq p z)

omit [T2Space X] [T2Space X'] [T2Space Y] [T2Space Y']
  [LocallyCompactSpace X] [LocallyCompactSpace X'] [LocallyCompactSpace Y] [LocallyCompactSpace Y']
  [SecondCountableTopology X] [SecondCountableTopology X']
  [SecondCountableTopology Y] [SecondCountableTopology Y'] in
theorem tensor_unit (M : SheafOfModules.{0} R) (l : FibreSquare u u' r sq p) :
    TensorMatch u u' r sq (Ringed.unit η M) d d' p :=
  ⟨l.rings,fun z => Ringed.unit_tensor η d d' z.val M T' T⟩

include a' hr' a b hM hr fm c c' b' in
theorem proper_pull_of_coherent (i : IsProperMap f) (j : IsProperMap g)
    (l : ∀ p, FibreSquare u u' r sq p) (h : Coherent R' ((Ringed.back η).obj M))
    (flat : ∀ p, FlatAlong u' ((Ringed.back η).obj M) p d') (x : ∀ p, Good u q (k p) d M) :
    IsIso (pullChange sq d d' q M) :=
  (sheafChange_iso sq (Ringed.unit η M) d d' c c' D D' q).mpr fun p =>
    proper_base_change u u' r sq (Ringed.unit η M) d d' c c' p b' q a' h hr' (flat p)
      a b hM hr (fm p) i j (l p).points (tensor_unit u u' r sq d d' p M (l p)) (x p)
end Oka.Grauert.BaseSquare
