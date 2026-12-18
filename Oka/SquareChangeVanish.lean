module

public import Oka.SquareChangeTop
public import Oka.SquareChangeTarget

/-! A zero higher direct image and surjectivity imply an isomorphism, with no assumption on the dimension of the new stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower TraceChange RegularSequence Stein.Open CohomologicalDimension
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
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hM : Coherent R M)

omit [T2Space Y'] [T2Space X] [T2Space X'] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [T2Space Y]
    [LocallyCompactSpace X'] [SecondCountableTopology X'] [LocallyCompactSpace Y']
    [SecondCountableTopology Y'] in
theorem bijective_of_vanishing (x : Subsingleton (source u.σ c (k p) M q))
    (t : Function.Surjective (baseChange sq v d d' c c' p D D' q)) :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := (Ringed.scalar r.σ p).toAlgebra
  let _ := structureAt c (im u.σ M q) (k p)
  have z (y : stalk S' p ⊗[stalk S (k p)] source u.σ c (k p) M q) : y = 0 := by
    induction y using TensorProduct.inductionOn with
    | tmul a b => rw [Subsingleton.elim b 0,TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha,hb,add_zero]
  exact ⟨fun a b _ => (z a).trans (z b).symm,t⟩

include hf hg m a' hN a b hM

theorem above_bound (s : relative M (k p) a hf < q) (t : relative N p a' hg ≤ q) :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) :=
  bijective_of_vanishing u u' r sq v d d' c c' p q
    ((Adic.stalk_zero_iff c (k p) (grauert_on_support u a b hf hM q).1).mpr
      (CohomologicalDimension.vanishes u M q (k p) a b hf s (Set.Subset.refl _) hM))
    (top_surjective u u' r sq v d d' c c' p b' q hf hg m a' hN a b hM s.le t)

theorem above_bound_flat (s : relative M (k p) a hf < q)
    (hr' : Coherent S' (SheafOfModules.unit S')) (fn' : FlatAlong u' N p d') :
    Function.Bijective (baseChange sq v d d' c c' p D D' q) :=
  bijective_of_vanishing u u' r sq v d d' c c' p q
    ((Adic.stalk_zero_iff c (k p) (grauert_on_support u a b hf hM q).1).mpr
      (CohomologicalDimension.vanishes u M q (k p) a b hf s (Set.Subset.refl _) hM))
    (flat_surjective u u' r sq v d d' c c' p b' q hf hg m a' hN hr' fn'
      (reduces_of_bound u d c (k p) b q hf a hM s.le).1)
end Oka.Grauert.BaseSquare
