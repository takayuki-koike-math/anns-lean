module

public import Oka.SquareFlatLiftMaps

/-! Identify the sum of the transported restrictions with the new specialization. -/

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

theorem viaSum {j : ℕ} (ha : n ≤ a) (hm : n ≤ m)
    (α : Fin j → (newLayer u u' r sq d' p N m ⟶ TraceLift.layer u (k p) d M a))
    (β : Fin j → (TraceLift.layer u (k p) d M n ⟶ newLayer u u' r sq d' p N n))
    (e : ∑ t, α t ≫ TraceLift.lower u (k p) d b M ha ≫ β t =
        newLower u u' r sq d' p b' N hm) (z : H u'.σ p N q) :
    ∑ t, viaShort u u' r sq d d' p b' i s b q (β t)
      ((TraceLift.levels u q (k p) d b M).down ha
        (viaDeep u u' r sq d d' p b' i s b q (α t) z)) =
    (TraceLift.levels u' q p d' b' N).send n z := by
  let x := (fromLayer u u' r sq d' p i s q N m).symm ((TraceLift.levels u' q p d' b' N).send m z)
  change ∑ t, fromLayer u u' r sq d' p i s q N n
    (Sheaf.H.map (β t) q (Sheaf.H.map (TraceLift.lower u (k p) d b M ha) q
      (Sheaf.H.map (α t) q x))) = _
  rw [← map_sum,FibreTensor.transition_cohomology α β e q x,
    fromLayer_lower u u' r sq d' p b' i s q hm]
  unfold x
  rw [AddEquiv.apply_symm_apply]
  exact TraceTower.send_down u' q p d' (point_local D' b' p) hm z
end Oka.Grauert.BaseSquare
