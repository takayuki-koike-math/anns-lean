module

public import Oka.SquareSheafCriteria
public import Oka.SquareTensorCriteria
public import Oka.ChangeScalarsSurjection

/-! For a quotient of the base the direct-image comparison is epic iff the maps on trace cohomology are surjective. -/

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

include hf hg in
theorem fibre_onto_iff (e : Function.Surjective (Ringed.scalar κ p)) :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar κ p).toAlgebra
    let _ := structureAt c (im σ M q) (k p)
    let _ := structureAt c' (im τ N q) p
    Function.Surjective (baseChange sq v d d' c c' p D D' q) ↔
      Function.Surjective (fibre sq v p q) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := (Ringed.scalar κ p).toAlgebra
  let _ := structureAt c (im σ M q) (k p)
  let _ := structureAt c' (im τ N q) p
  exact (surjective_iff sq v d d' c c' p D D' q hf hg).trans
    (ChangeScalars.extend_onto_iff (semilinear sq v d d' c c' p hf hg q) e)

include c c' D D' hf hg in
theorem quotient_epi (e : ∀ z, Function.Surjective (Ringed.scalar κ z)) :
    Epi (sheafChange sq v d d' q) ↔ ∀ z, Function.Surjective (fibre sq v z q) :=
  (sheafChange_epi sq v d d' c c' D D' q).trans
    (forall_congr' fun z => fibre_onto_iff sq v d d' c c' z D D' q hf hg (e z))
end Oka.Grauert.BaseSquare
