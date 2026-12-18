module

public import Oka.SquareFlatCanonical
public import Oka.ClosedFibreConstant

/-! Canonical pullback criteria by closed-fibre dimension and adjacent vanishing on the original base. -/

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
variable (i : IsProperMap f) (j : IsProperMap g)
variable (l : ∀ p, JetSquare u u' r sq p)

include a' hr' a b hM hr c c' b' hrx i j l

include fm in
theorem jets_gap (t : ∀ p, DegreeGap.Vanishes u d (k p) q M ∨
    DegreeGap.Vanishes u d (k p) (q+1) M) : IsIso (pullChange sq d d' q M) :=
  pull_of_jets u u' r sq d d' c c' b' q a' hr' a b hM hr fm hrx i j l
    (fun p => (t p).elim (DegreeGap.good u d (k p) q)
      (DegreeGap.previous u c d a b (properSupport_of_proper i M) hM hr (k p) (fm p) q))

include fm in
theorem jets_all (t : ∀ p, DegreeGap.Separated u d (k p) M) :
    ∀ n, IsIso (pullChange sq d d' n M) :=
  fun n => jets_gap u u' r sq d d' c c' b' n a' hr' a b hM hr fm hrx i j l (fun p => t p n)

theorem jets_constant (hc : (D.map ⊤).comp c = b.scalars)
    (flat : ∀ x, FlatOver u M d x) (hD : ∀ V, Function.Injective (D.map V))
    (e : ∀ p, ∀ᶠ y in 𝓝 (k p), ClosedFibre.h u M c d q y = ClosedFibre.h u M c d q (k p)) :
    IsIso (pullChange sq d d' q M) :=
  pull_of_jets u u' r sq d d' c c' b' q a' hr' a b hM hr (fun _ x _ => flat x) hrx i j l
    (fun p => ((ClosedFibre.adjacent u c d a b (properSupport_of_proper i M)
      hM hc flat hr hD q (k p)).mp (e p)).1)
end Oka.Grauert.BaseSquare
