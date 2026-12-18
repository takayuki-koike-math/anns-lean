module

public import Oka.SquareDerivedComparison

/-! The derived arrow is semilinear on stalks, intertwining both dimension shifts. -/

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

abbrev onStalk (q : ℕ) :=
  Ringed.stalkMap κ c c' p (derived sq v d d' q)

theorem stalk_natural (q : ℕ) (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁)
    (e : a ≫ w = v ≫ (direct η).map b) (x : source σ c (k p) M q) :
    onStalk sq w d d' c c' p q (leftMap σ c (k p) a q x) =
      leftMap τ c' p b q (onStalk sq v d d' c c' p q x) :=
  Ringed.natural κ c c' p _ _ _ _ (derived_natural sq v d d' q a b w e) x

theorem stalk_step (q : ℕ) (x : source σ c (k p) (Godement.row d M).X₃ q) :
    onStalk sq v d d' c c' p (q+1)
      (boundary σ c (k p) (Godement.row_exact d M) q x) =
    boundary τ c' p (Godement.row_exact d' N) q
      (onStalk sq (Ringed.quotient η d d' v) d d' c c' p q x) :=
  Ringed.natural κ c c' p _ _ _ _ (derived_step sq v d d' q) x
end Oka.Grauert.BaseSquare
