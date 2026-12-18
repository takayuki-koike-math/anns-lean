module

public import Oka.SquareChangeTrace
public import Oka.StalkFlat

/-! Comparison on higher direct images under exact reduction and freeness assumptions. -/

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
variable (hn : (im u'.σ N q).IsFiniteType)

include m hf hg y hn in
theorem stalk_surjective (x : Good u q (k p) d M) :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar r.σ p).toAlgebra
    let _ := structureAt c (im u.σ M q) (k p)
    let _ := structureAt c' (im u'.σ N q) p
    Function.Surjective (baseChange sq v d d' c c' p D D' q) := by
  have : Module.Finite (stalk S' p) (H u'.σ p N q) := TraceGerm.finite u'.σ c' p N hg q hn
  exact (BaseSquare.surjective_iff sq v d d' c c' p D D' q hf hg).mpr
    (trace_surjective u u' r sq v d d' c c' p b' q hf hg m y x)

include m b hf hg y hn in
theorem stalk_bijective (hm : (im u.σ M q).IsFiniteType)
    (x : Reduces u.σ (k p) q (maximal D (k p)) (toClosed u d {k p} M))
    (t : LocalRank.FreeAt c' (im u'.σ N q) p) :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar r.σ p).toAlgebra
    let _ := structureAt c (im u.σ M q) (k p)
    let _ := structureAt c' (im u'.σ N q) p
    Function.Bijective (baseChange sq v d d' c c' p D D' q) := by
  have : Module.Finite (stalk S' p) (H u'.σ p N q) := TraceGerm.finite u'.σ c' p N hg q hn
  have : Module.Finite (stalk S (k p)) (H u.σ (k p) M q) := TraceGerm.finite u.σ c (k p) M hf q hm
  let _ := structureAt c' (im u'.σ N q) p
  have : Module.Free (stalk S' p) (source u'.σ c' p N q) := t
  have : Module.Free (stalk S' p) (H u'.σ p N q) :=
    Module.Free.of_equiv (toTrace u'.σ c' p N hg q)
  exact (BaseSquare.bijective_iff sq v d d' c c' p D D' q hf hg).mpr
    (trace_bijective u u' r sq v d d' c c' p b' q hf hg m b y x)
end Oka.Grauert.BaseSquare
