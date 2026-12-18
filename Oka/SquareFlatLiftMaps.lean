module

public import Oka.SquareFlatLiftDirect

/-! Additive maps in cohomology along the two sides of the factorization. -/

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
variable [T2Space Y'] (b' : Atlas B') (l : TensorJets u u' r sq v d d' p)
variable (i : Topology.IsClosedEmbedding (onFibre sq p)) (s : Function.Surjective (onFibre sq p))
open TraceFormal
variable [T2Space Y] (b : Atlas B)
variable {a m : ℕ}
variable [T2Space X'] (q : ℕ)

def viaDeep (α : newLayer u u' r sq d' p N m ⟶ TraceLift.layer u (k p) d M a) :
    H u'.σ p N q →+ (TraceLift.levels u q (k p) d b M).group a :=
  (Sheaf.H.map α q).comp ((fromLayer u u' r sq d' p i s q N m).symm.toAddMonoidHom.comp
    ((TraceLift.levels u' q p d' b' N).send m))

def viaShort (β : TraceLift.layer u (k p) d M n ⟶ newLayer u u' r sq d' p N n) :
    (TraceLift.levels u q (k p) d b M).group n →+
      (TraceLift.levels u' q p d' b' N).group n :=
  (fromLayer u u' r sq d' p i s q N n).toAddMonoidHom.comp (Sheaf.H.map β q)

include l in
theorem viaDeep_apply (α : newLayer u u' r sq d' p N m ⟶ TraceLift.layer u (k p) d M a)
    (t : stalk S' p) (y : stalk S (k p))
    (e : jetCoefficient u u' r sq v d' p m (jetMk r p m t) ≫ α =
      TraceGerm.scalar u.σ (k p) M y ≫ TraceLift.reduce u (k p) d M a)
    (x : H u.σ (k p) M q) :
    viaDeep u u' r sq d d' p b' i s b q α (t • (show H u'.σ p N q from fibre sq v p q x)) =
      (TraceLift.levels u q (k p) d b M).send a (y • x) := by
  change Sheaf.H.map α q ((fromLayer u u' r sq d' p i s q N m).symm
    ((TraceLift.levels u' q p d' b' N).send m
      (t • (show H u'.σ p N q from fibre sq v p q x)))) = _
  rw [← fromLayer_coeff u u' r sq v d d' p b' l i s,AddEquiv.symm_apply_apply,
    ← Sheaf.H.map_comp_apply,e,Sheaf.H.map_comp_apply]
  rfl

include l in
theorem viaShort_apply (β : TraceLift.layer u (k p) d M n ⟶ newLayer u u' r sq d' p N n)
    (t : stalk S' p)
    (e : TraceLift.reduce u (k p) d M n ≫ β =
      jetCoefficient u u' r sq v d' p n (jetMk r p n t)) (x : H u.σ (k p) M q) :
    viaShort u u' r sq d d' p b' i s b q β ((TraceLift.levels u q (k p) d b M).send n x) =
      (TraceLift.levels u' q p d' b' N).send n (t • (show H u'.σ p N q from fibre sq v p q x)) := by
  change fromLayer u u' r sq d' p i s q N n (Sheaf.H.map β q
    (Sheaf.H.map (TraceLift.reduce u (k p) d M n) q x)) = _
  rw [← Sheaf.H.map_comp_apply,e]
  exact fromLayer_coeff u u' r sq v d d' p b' l i s q n t x
end Oka.Grauert.BaseSquare
