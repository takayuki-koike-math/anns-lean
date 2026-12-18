module

public import Oka.SquareFlatLiftStalk

/-! Flat base change on trace cohomology and a criterion using only the rings of the infinitesimal fibres. -/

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
variable (i : Topology.IsClosedEmbedding (onFibre sq p)) (s : Function.Surjective (onFibre sq p))
variable (l : TensorJets u u' r sq v d d' p)

include a b a' b' hf hg hM hN i s l in
theorem flat_base_fibre (hc : (D.map ⊤).comp c = b.scalars) (w : BaseFlat r p) (q : ℕ) :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar r.σ p).toAlgebra
    Function.Bijective (tensorFibre sq v d d' c c' p D D' q hf hg) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := (Ringed.scalar r.σ p).toAlgebra
  let _ := structureAt c (im u.σ M q) (k p)
  let _ := structureAt c' (im u'.σ N q) p
  exact (bijective_iff sq v d d' c c' p D D' q hf hg).mp
    (flat_base_stalk u u' r sq v d d' c c' p a b a' b' hf hg hM hN i s l hc w q)

include a b a' b' hf hg hM hN i s in
theorem flat_base_test (hc : (D.map ⊤).comp c = b.scalars) (w : BaseFlat r p)
    (j : ∀ z, JetTest u u' r sq p z)
    (e : ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T)) (q : ℕ) :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) :=
  flat_base_stalk u u' r sq v d d' c c' p a b a' b' hf hg hM hN i s
    (tensor_jets u u' r sq v d d' p j e) hc w q
end Oka.Grauert.BaseSquare
