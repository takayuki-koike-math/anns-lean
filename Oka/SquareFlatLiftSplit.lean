module

public import Oka.SquareFlatLiftTransition
public import Oka.FibreTensorTransitionMap

/-! Split the change of infinitesimal levels through the old fibre. -/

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

abbrev Stages (n a m : ℕ) :=
  let _ := ring D (k p)
  let _ := ring D' p
  FlatLift.Factorization (Ringed.scalar r.σ p)
    (maximal D (k p) ^ a) (maximal D' p ^ n) (maximal D' p ^ m)

include d l i s in
theorem split_layers (ha : n ≤ a) (hm : n ≤ m) (w : Stages r p n a m) :
    let _ := ring D (k p)
    let _ := ring D' p
    ∃ (α : Fin w.rank → (newLayer u u' r sq d' p N m ⟶ TraceLift.layer u (k p) d M a))
      (β : Fin w.rank → (TraceLift.layer u (k p) d M n ⟶ newLayer u u' r sq d' p N n)),
      (∀ j, ∀ t : stalk S' p, jetCoefficient u u' r sq v d' p m (jetMk r p m t) ≫ α j =
        TraceGerm.scalar u.σ (k p) M (w.weight j t) ≫ TraceLift.reduce u (k p) d M a) ∧
      (∀ j, TraceLift.reduce u (k p) d M n ≫ β j =
        jetCoefficient u u' r sq v d' p n (jetMk r p n (w.coeff j))) ∧
      ∑ j, α j ≫ TraceLift.lower u (k p) d b M ha ≫ β j =
        newLower u u' r sq d' p b' N hm := by
  let _ := ring D (k p)
  let _ := ring D' p
  intro _ _
  let _ := (isFiniteLength_iff_isNoetherian_isArtinian.mp (jetOver_length r p b b' m)).1
  have : Module.Finite (stalk S (k p))
      (BaseTensor.res (Ringed.scalar r.σ p) (stalk S' p ⧸ maximal D' p ^ m)) :=
    (inferInstance : Module.Finite (stalk S (k p)) (jetOver r p m))
  have e : Ideal.map (Ringed.scalar r.σ p) (maximal D (k p) ^ n) ≤ maximal D' p ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (maps_maximal r p)) n
  exact FibreTensor.lift_transition w
    (jet_family u u' r sq v d d' p b' l i s 0 m)
    (jet_family u u' r sq v d d' p b' l i s 0 n)
    (at_power u 0 (k p) d b M a) (at_power u 0 (k p) d b M n)
    (Ideal.map_le_iff_le_comap.mp e) (TraceLift.reduce_lower u (k p) d b M ha)
    (jet_lower u u' r sq v d d' p b' l i s hm)
end Oka.Grauert.BaseSquare
