module

public import Oka.SquareTensorDefinition

/-! Intertwining scalar extension with the two isomorphisms of proper base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')
variable {B : Functions Y} {B' : Functions Y'} (D : Thickening S B) (D' : Thickening S' B')
variable (q : ℕ)
open StalkRing TraceTower
open scoped TensorProduct

def toTrace [T2Space X] (σ : Ringed.Arrow R S f) (c : ℂ →+* Coeff S ⊤) (y : Y)
    (M : SheafOfModules.{0} R) (hf : ProperSupport f M) (q : ℕ) :
    let _ := structureAt c (im σ M q) y
    source σ c y M q ≃ₗ[stalk S y] H σ y M q :=
  TraceGerm.linear σ c y M hf q

variable [T2Space X] [T2Space X'] (hf : ProperSupport f M) (hg : ProperSupport g N)

theorem toTrace_comm (x : source σ c (k p) M q) :
    let _ := structureAt c (im σ M q) (k p)
    let _ := structureAt c' (im τ N q) p
    toTrace τ c' p N hg q (onStalk sq v d d' c c' p q x) =
      semilinear sq v d d' c c' p hf hg q (toTrace σ c (k p) M hf q x) :=
  comparison sq v d d' c c' p hf hg q x

theorem transport :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar κ p).toAlgebra
    let _ := structureAt c (im σ M q) (k p)
    let _ := structureAt c' (im τ N q) p
    ∀ z : stalk S' p ⊗[stalk S (k p)] source σ c (k p) M q,
      toTrace τ c' p N hg q (baseChange sq v d d' c c' p D D' q z) =
        tensorFibre sq v d d' c c' p D D' q hf hg
          (LinearEquiv.baseChange _ (stalk S' p) _ _ (toTrace σ c (k p) M hf q) z) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := (Ringed.scalar κ p).toAlgebra
  let _ := structureAt c (im σ M q) (k p)
  let _ := structureAt c' (im τ N q) p
  exact ChangeScalars.transport (onStalk sq v d d' c c' p q) (semilinear sq v d d' c c' p hf hg q)
    (toTrace σ c (k p) M hf q) (toTrace τ c' p N hg q)
    (toTrace_comm sq v d d' c c' p q hf hg)
end Oka.Grauert.BaseSquare
