module

public import Oka.SquareFreeScalar
public import Oka.AbOverFromDirect

/-! Finite free change of the base stalk on trace cohomology. No coefficient flatness, coherence or specialization test is needed. -/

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

variable [T2Space X'] (t : Topology.IsClosedEmbedding (onFibre sq p))
variable (s : Function.Surjective (onFibre sq p))

theorem scalar_formula (q : ℕ) (a : stalk S' p) (x : H u.σ (k p) M q) :
    AbOver.fromDirect (onFibre sq p) t s (trace g p N) q
      (Sheaf.H.map (scalarArrow u u' r sq v p a) q x) =
        a • (show H u'.σ p N q from fibre sq v p q x) := by
  unfold scalarArrow
  rw [AbOver.fromDirect_formula]
  rfl

include t s in
theorem free_trace (b : Atlas B) (l : ∀ z, PointExtension u u' r sq v d d' p z)
    (m : FiniteFreeAt r p) (q : ℕ) :
    let _ := ring D (k p)
    ∃ e : (baseModule r p ⊗[stalk S (k p)] H u.σ (k p) M q) ≃+ H u'.σ p N q,
      ∀ (a : stalk S' p) x, e ((show baseModule r p from a) ⊗ₜ[stalk S (k p)] x) =
        a • (show H u'.σ p N q from fibre sq v p q x) := by
  let _ := ring D (k p)
  let _ := StalkRing.isLocal D b (k p)
  let _ := m.1
  let _ := m.2
  have h : FibreTensor.Stalks (action u.σ (k p) D d M q) (scalarArrow u u' r sq v p) :=
    scalar_represents u u' r sq v d d' p t.isInducing s l
  obtain ⟨e,he⟩ := h.free
  let j := AbOver.fromDirect (onFibre sq p) t s (trace g p N) q
  refine ⟨e.trans j,fun a x => ?_⟩
  exact (congrArg j (he a x)).trans (scalar_formula u u' r sq v p t s q a x)
end Oka.Grauert.BaseSquare
