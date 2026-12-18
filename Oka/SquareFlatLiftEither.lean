module

public import Oka.SquareFlatLiftArtin

/-! Combine the flat-base and flat-family criteria point by point on the new base. -/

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
open TraceChange
variable (hr : Coherent S (SheafOfModules.unit S)) (hr' : Coherent S' (SheafOfModules.unit S'))
variable (q : ℕ)

include a b a' b' hf hM hr hr' t hrx in
theorem either_at (i : ∀ z, JetTest u u' r sq p z)
    (w : BaseFlat r p ∨ (FlatAlong u M (k p) d ∧ Good u q (k p) d M)) :
    Function.Bijective (baseChange sq (Ringed.unit η M) d d' c c' p D D' q) := by
  rcases w with w|⟨fm,x⟩
  · exact flat_pull_at u u' r sq d d' c c' p a b a' b' hf hM t hrx w i q
  · have hN := Ringed.back_coherent η d d' T' T hM hrx
    have e := fun z : Fiber g p => Ringed.unit_tensor η d d' z.val M T' T
    exact base_change u u' r sq (Ringed.unit η M) d d' c c' p b' q hf
      (cartesian_back sq d d' T T' t hf)
      ⟨cartesian_embedding u u' r sq p t, (cartesian_bijective sq p t).2,
        fun z => closed_of_jets u u' r sq (Ringed.unit η M) d d' p z b b' (i z) (e z)⟩
      a' hN hr'
      (flat_of_tests u u' r sq (Ringed.unit η M) d d' p a' b' hN.1 fm i e)
      a b hM hr fm x

include a b a' b' hf hM c c' hr hr' t hrx j in
theorem either_pull (w : ∀ p, BaseFlat r p ∨ (FlatAlong u M (k p) d ∧ Good u q (k p) d M)) :
    IsIso (pullChange sq d d' q M) :=
  (sheafChange_iso sq (Ringed.unit η M) d d' c c' D D' q).mpr fun p =>
    either_at u u' r sq d d' c c' p a b a' b' hf hM t hrx hr hr' q (j p) (w p)
end Oka.Grauert.BaseSquare
