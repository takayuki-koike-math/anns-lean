module

public import Oka.SquareTensorTrace

/-! Surjectivity and bijectivity can be checked after passing to trace cohomology. -/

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

variable [T2Space X] [T2Space X'] (hf : ProperSupport f M) (hg : ProperSupport g N)

theorem surjective_iff :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar κ p).toAlgebra
    let _ := structureAt c (im σ M q) (k p)
    let _ := structureAt c' (im τ N q) p
    Function.Surjective (baseChange sq v d d' c c' p D D' q) ↔
      Function.Surjective (tensorFibre sq v d d' c c' p D D' q hf hg) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := (Ringed.scalar κ p).toAlgebra
  let _ := structureAt c (im σ M q) (k p)
  let _ := structureAt c' (im τ N q) p
  exact ChangeScalars.surjective_iff (onStalk sq v d d' c c' p q) (semilinear sq v d d' c c' p hf hg q)
    (toTrace σ c (k p) M hf q) (toTrace τ c' p N hg q)
    (toTrace_comm sq v d d' c c' p q hf hg)

theorem bijective_iff :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar κ p).toAlgebra
    let _ := structureAt c (im σ M q) (k p)
    let _ := structureAt c' (im τ N q) p
    Function.Bijective (baseChange sq v d d' c c' p D D' q) ↔
      Function.Bijective (tensorFibre sq v d d' c c' p D D' q hf hg) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := (Ringed.scalar κ p).toAlgebra
  let _ := structureAt c (im σ M q) (k p)
  let _ := structureAt c' (im τ N q) p
  exact ChangeScalars.bijective_iff (onStalk sq v d d' c c' p q) (semilinear sq v d d' c c' p hf hg q)
    (toTrace σ c (k p) M hf q) (toTrace τ c' p N hg q)
    (toTrace_comm sq v d d' c c' p q hf hg)
end Oka.Grauert.BaseSquare
