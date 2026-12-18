module

public import Oka.SquareJetFormula

/-! The cohomology of every thickened fibre on the new base from one specialization on the old base. -/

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

include b b' m k' hf a hM hr fm c in
theorem jet_iso (x : Good u q (k p) d M) (n : ℕ) :
    let _ := ring D (k p)
    ∃ e : (jetOver r p n ⊗[StalkRing.stalk S (k p)] H u.σ (k p) M q) ≃+
        level u' q p d' (pointIdeal D' p) N n,
      ∀ t w, e (jetMk r p n t ⊗ₜ[StalkRing.stalk S (k p)] w) =
        send u' q p d' (pointIdeal D' p) N n
          (t • (show H u'.σ p N q from fibre sq v p q w)) := by
  let _ := ring D (k p)
  obtain ⟨e,l⟩ := TraceTensor.finite_length u q c (k p) d a b hf hM hr fm x
    (jetCoefficient u u' r sq v d' p n) (jetOver_length r p b b' n)
    (jet_represents u u' r sq v d d' p b b' m k' n)
  let j := AbOver.fromDirect (onFibre sq p) m.embedding m.onto (jetTrace u' d' p N n) q
  refine ⟨e.trans j,fun t w => ?_⟩
  rw [AddEquiv.trans_apply,l,jet_coefficient_mk u u' r sq v d d' p b b' m k']
  exact jetArrow_formula u u' r sq v d' p m.embedding m.onto q n t w
end Oka.Grauert.BaseSquare
