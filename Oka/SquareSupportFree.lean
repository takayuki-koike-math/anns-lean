module

public import Oka.SquareSupportProper
public import Oka.SquareSheafPull
public import Oka.SquareFreeSheaf

/-! Finite flat pullback in all degrees for a module with proper support. No coherence, flatness of the module or specialization is required. -/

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

variable [T2Space X] [T2Space X'] [T2Space Y] [T2Space Y'] [LocallyCompactSpace Y']
variable (b : Atlas B) (hf : ProperSupport f M) (t : Cartesian sq)
variable (m : ∀ p, FiniteFlatAt r p)
variable (a : ∀ p z, RingPushout u u' r sq p z)

include b hf t m a c c' in
theorem finite_flat_tensor
    (l : ∀ p, ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T))
    (q : ℕ) : IsIso (sheafChange sq v d d' q) :=
  cartesian_flat u u' r sq v d d' c c' b hf
    (cartesian_tensor sq v d d' T T' t hf (fun p z => (l p z).2)) t m a l q

include b hf t m a c c' in
theorem finite_flat_pull (q : ℕ) : IsIso (pullChange sq d d' q M) :=
  finite_flat_tensor u u' r sq (Ringed.unit η M) d d' c c' b hf t m a
    (fun _ z => Ringed.unit_tensor η d d' z.val M T' T) q
end Oka.Grauert.BaseSquare
