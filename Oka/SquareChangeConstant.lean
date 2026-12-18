module

public import Oka.SquareChangeFlat
public import Oka.ClosedFibreConstant

/-! Flat families with constant fibre dimension over a reduced original base. The new base may contain nilpotents. -/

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
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (fm : FlatAlong u M (k p) d)

variable (hc : (D.map ⊤).comp c = b.scalars) (flat : ∀ x, FlatOver u M d x)
variable (hD : ∀ V, Function.Injective (D.map V))

include a' hN hr' fn' a b hM hr hc flat hD

include m hf hg in
theorem of_constant (e : ∀ᶠ y in 𝓝 (k p), ClosedFibre.h u M c d q y = ClosedFibre.h u M c d q (k p)) :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) := by
  obtain ⟨x,z⟩ := (ClosedFibre.adjacent u c d a b hf hM hc flat hr hD q (k p)).mp e
  exact flat_bijective u u' r sq v d d' c c' p b' q hf hg m a' hN hr' fn' a b hM hr
    (fun x _ => flat x) x z

include b' in
theorem proper_constant (i : IsProperMap f) (j : IsProperMap g)
    (t : Function.Bijective (onFibre sq p)) (l : TensorMatch u u' r sq v d d' p)
    (e : ∀ᶠ y in 𝓝 (k p), ClosedFibre.h u M c d q y = ClosedFibre.h u M c d q (k p)) :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) :=
  of_constant u u' r sq v d d' c c' p b' q
    (properSupport_of_proper i M) (properSupport_of_proper j N)
    (tensor_proper u u' r sq v d d' p b' l b j t) a' hN hr' fn' a b hM hr hc flat hD e
end Oka.Grauert.BaseSquare
