module

public import Oka.SquareFibreTensor
public import Oka.SquareTensorCriteria
public import Oka.ChangeScalarsSquare

/-! Transferring closed-fibre surjectivity to the tensor comparison on ordinary traces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower TraceChange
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

variable (b : Atlas B)
variable (y : Reduces u'.σ p q (maximal D' p) (toClosed u' d' {p} N))

include m y in
theorem trace_surjective [Module.Finite (stalk S' p) (H u'.σ p N q)]
    (x : Good u q (k p) d M) :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar r.σ p).toAlgebra
    Function.Surjective (tensorFibre sq v d d' c c' p D D' q hf hg) := by
  let _ := ring D (k p)
  let _ := ring D' p
  exact ChangeScalars.square_onto (semilinear sq v d d' c c' p hf hg q)
    (induced u.σ (k p) q (toClosed u d {k p} M))
    (induced u'.σ p q (toClosed u' d' {p} N))
    (onClosed u u' r sq v d d' p b' q)
    (fun z => (BaseSquare.specialize u u' r sq v d d' p b' q z).symm)
    (maximal D' p) x (bijective_of_match u u' r sq v d d' p b' m q).2 y.2
    ((StalkRing.jacobson D' b' p).trans Ideal.jacobson_bot).le

include b m y in
theorem trace_bijective [Module.Finite (stalk S (k p)) (H u.σ (k p) M q)]
    [Module.Finite (stalk S' p) (H u'.σ p N q)] [Module.Projective (stalk S' p) (H u'.σ p N q)]
    (x : Reduces u.σ (k p) q (maximal D (k p)) (toClosed u d {k p} M)) :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar r.σ p).toAlgebra
    Function.Bijective (tensorFibre sq v d d' c c' p D D' q hf hg) := by
  let _ := ring D (k p)
  let _ := ring D' p
  exact ChangeScalars.square_bijective (semilinear sq v d d' c c' p hf hg q)
    (induced u.σ (k p) q (toClosed u d {k p} M))
    (induced u'.σ p q (toClosed u' d' {p} N))
    (onClosed u u' r sq v d d' p b' q)
    (fun z => (BaseSquare.specialize u u' r sq v d d' p b' q z).symm)
    (maximal D (k p)) (maximal D' p) x.1 y.2 (maps_maximal r p) (residue_onto r p b)
    ((StalkRing.jacobson D' b' p).trans Ideal.jacobson_bot).le
    (bijective_of_match u u' r sq v d d' p b' m q) x.2
end Oka.Grauert.BaseSquare
