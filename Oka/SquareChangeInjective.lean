module

public import Oka.BaseTensorDetect
public import Oka.SquareJetSource

/-! The arbitrary comparison on derived stalks is injective under one specialization. Only the old family needs coherence. -/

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
variable (fn' : FlatAlong u' N p d')
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (fm : FlatAlong u M (k p) d)

include hf hg m fn' a b hM hr fm in
theorem flat_injective (x : Good u q (k p) d M) :
    Function.Injective (baseChange sq v d d' c c' p D D' q) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := StalkRing.isLocal D' b' p
  let _ := StalkRing.noetherian D' b' p
  let _ := structureAt c (im u.σ M q) (k p)
  let _ := structureAt c' (im u'.σ N q) p
  let _ := StalkModule.finite c (im u.σ M q) (k p) (grauert_on_support u a b hf hM q).1
  apply BaseTensor.detect (onStalk sq v d d' c c' p q) (maximal D' p)
  · rw [maximal_eq D' b' p]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  intro n
  let w := send u' q p d' (TraceFormal.pointIdeal D' p) N n
  let l := toTrace u'.σ c' p N hg q
  obtain ⟨e,he⟩ := jet_source u u' r sq v d d' c c' p b b' m fn' q hf a hM hr fm hg x n
  refine ⟨AddCommGrpCat.of (level u' q p d' (TraceFormal.pointIdeal D' p) N n),
    w.toAddMonoidHom.comp l.toAddEquiv.toAddMonoidHom, e, fun t y => ?_⟩
  exact (he t y).trans (congrArg w (l.map_smul t (onStalk sq v d d' c c' p q y)).symm)
end Oka.Grauert.BaseSquare
