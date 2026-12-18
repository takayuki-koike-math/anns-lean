module

public import Oka.SquareJetIso
public import Oka.SquareTensorDefinition

/-! The jet comparison on the actual stalks of the derived direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower RegularSequence StalkRing ClosedSupport Stein.Open TraceChange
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
variable [T2Space Y] [T2Space Y'] (b : Atlas B) (b' : Atlas B')
variable (m : FibreMatch u u' r sq v d d' p b')
variable (k' : FlatAlong u' N p d')
open TraceTensor TraceFormal
open scoped TensorProduct
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable [T2Space X'] (q : ℕ)
variable (hf : ProperSupport f M)
variable (a : Atlas A) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (fm : FlatAlong u M (k p) d)

variable (hg : ProperSupport g N)

include b b' m k' hf hg a hM hr fm in
theorem jet_source (x : Good u q (k p) d M) (n : ℕ) :
    let _ := ring D (k p)
    let _ := structureAt c (im u.σ M q) (k p)
    ∃ e : (jetOver r p n ⊗[StalkRing.stalk S (k p)] source u.σ c (k p) M q) ≃+
        level u' q p d' (pointIdeal D' p) N n,
      ∀ t w, e (jetMk r p n t ⊗ₜ[StalkRing.stalk S (k p)] w) =
        send u' q p d' (pointIdeal D' p) N n
          (t • toTrace u'.σ c' p N hg q (onStalk sq v d d' c c' p q w)) := by
  let _ := ring D (k p)
  let _ := structureAt c (im u.σ M q) (k p)
  obtain ⟨e,l⟩ := jet_iso u u' r sq v d d' c p b b' m k' q hf a hM hr fm x n
  let j := (toTrace u.σ c (k p) M hf q).lTensor (jetOver r p n)
  refine ⟨j.toAddEquiv.trans e,fun t w => ?_⟩
  exact (l t (toTrace u.σ c (k p) M hf q w)).trans
    (congrArg (fun y : H u'.σ p N q => send u' q p d' (pointIdeal D' p) N n (t • y))
      (comparison sq v d d' c c' p hf hg q w).symm)
end Oka.Grauert.BaseSquare
