module

public import Oka.SquareJetArrow

/-! The comparison realizes tensor coefficients on the original topological fibre. -/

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
variable [T2Space Y] [T2Space Y'] (b : Atlas B) (b' : Atlas B')
variable (m : FibreMatch u u' r sq v d d' p b')
variable (k' : FlatAlong u' N p d')
open TraceTensor TraceFormal
open scoped TensorProduct

include b m k'

theorem jetPoint_iso (n : ℕ) :
    let _ := ring D (k p)
    ∃ e : (jetOver r p n ⊗[StalkRing.stalk S (k p)]
        pointModule u (k p) d (onFibre sq p z) M) ≃+
      AbPoint.V (onFibre sq p z) ((directAb (onFibre sq p)).obj (jetTrace u' d' p N n)),
      ∀ t w, e (jetMk r p n t ⊗ₜ[StalkRing.stalk S (k p)] w) =
        AbPoint.map (onFibre sq p z) (jetArrow u u' r sq v d' p n t)
          (TraceTensor.stalk (Fiber f (k p)) d M (onFibre sq p z) w) := by
  let _ := ring D (k p)
  obtain ⟨e,l⟩ := point_realize u u' r sq v d d' p z b b' m k' n
  let t := m.embedding.isInducing
  let a := TraceOver.directEquiv (onFibre sq p) t z (jetTrace u' d' p N n)
  let w := TraceTensor.stalk (Fiber g p) d' (piece u' d' (pointIdeal D' p) N n) z
  refine ⟨e.trans (w.trans a.symm),fun r' y => ?_⟩
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,l,AddEquiv.symm_apply_eq]
  exact (jetPoint u u' r sq v d d' p z t n r' y).symm

theorem jet_represents (n : ℕ) :
    TraceTensor.Represents u (k p) d (jetCoefficient u u' r sq v d' p n) := by
  let _ := ring D (k p)
  intro x
  obtain ⟨z,rfl⟩ := m.onto x
  obtain ⟨e,l⟩ := jetPoint_iso u u' r sq v d d' p z b b' m k' n
  refine ⟨e,fun y w => ?_⟩
  have h := l (jetLift r p n y) w
  rw [jetLift_spec] at h
  exact h

theorem jet_coefficient_mk (n : ℕ) (t : StalkRing.stalk S' p) :
    jetCoefficient u u' r sq v d' p n (jetMk r p n t) = jetArrow u u' r sq v d' p n t := by
  let _ := ring D (k p)
  apply AbPoint.ext
  intro x w
  obtain ⟨z,rfl⟩ := m.onto x
  obtain ⟨y,rfl⟩ := (TraceTensor.stalk (Fiber f (k p)) d M (onFibre sq p z)).surjective w
  obtain ⟨e,l⟩ := jetPoint_iso u u' r sq v d d' p z b b' m k' n
  have h := l (jetLift r p n (jetMk r p n t)) y
  rw [jetLift_spec] at h
  exact h.symm.trans (l t y)
end Oka.Grauert.BaseSquare
