module

public import Oka.SquareFlatLiftEither

/-! Only over non-flat points of the base arrow does one need a flat family and the specialization or gap hypothesis. -/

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

include a b a' b' hf hM c c' hr hr' t hrx

theorem either_artin
    (e : ∀ p x, Function.Surjective (fibreRings u u' r sq p x) ∧ ArtinTest u u' r sq p x)
    (w : ∀ p, ¬BaseFlat r p → FlatAlong u M (k p) d ∧ Good u q (k p) d M) :
    IsIso (pullChange sq d d' q M) :=
  either_pull u u' r sq d d' c c' a b a' b' hf hM t
    (fun p => ((cartesian_jets_iff u u' r sq p t a b b').mpr (e p)).jets) hrx hr hr' q
    (fun p => or_iff_not_imp_left.mpr (w p))

include j in
theorem either_gap
    (w : ∀ p, ¬BaseFlat r p → FlatAlong u M (k p) d ∧
      (DegreeGap.Vanishes u d (k p) q M ∨ DegreeGap.Vanishes u d (k p) (q+1) M)) :
    IsIso (pullChange sq d d' q M) := by
  apply either_pull u u' r sq d d' c c' a b a' b' hf hM t j hrx hr hr' q
  intro p
  refine or_iff_not_imp_left.mpr fun e => ?_
  obtain ⟨fm,x⟩ := w p e
  exact ⟨fm,x.elim (DegreeGap.good u d (k p) q)
    (DegreeGap.previous u c d a b hf hM hr (k p) fm q)⟩
end Oka.Grauert.BaseSquare
