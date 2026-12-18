module

public import Oka.SquareDerivedInduction

/-! Comparison morphism for any ringed square and uniqueness by epimorphic dimension shifts. -/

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

def derived (q : ℕ) : im σ M q ⟶ push κ (im τ N q) :=
  (systems sq d d' q).arrow v

@[reassoc]
theorem derived_natural (q : ℕ) (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁)
    (e : a ≫ w = v ≫ (direct η).map b) :
    ((direct σ).rightDerived q).map a ≫ derived sq w d d' q =
      derived sq v d d' q ≫ (direct κ).map (((direct τ).rightDerived q).map b) :=
  (systems sq d d' q).natural v a b w e

theorem derived_zero : derived sq v d d' 0 = zero sq v := rfl

@[reassoc]
theorem derived_step (q : ℕ) : shift σ d M q ≫ derived sq v d d' (q+1) =
    derived sq (Ringed.quotient η d d' v) d d' q ≫ (direct κ).map (shift τ d' N q) :=
  lift_eq v d d' (systems sq d d' q)

theorem unique
    (w : ∀ {A : SheafOfModules.{0} R} {B : SheafOfModules.{0} R'},
      (A ⟶ push η B) → ∀ q : ℕ, im σ A q ⟶ push κ (im τ B q))
    (base : ∀ {A B} (u : A ⟶ push η B), w u 0 = zero sq u)
    (step : ∀ {A B} (u : A ⟶ push η B) (q : ℕ), shift σ d A q ≫ w u (q+1) =
      w (Ringed.quotient η d d' u) q ≫ (direct κ).map (shift τ d' B q))
    (q : ℕ) : w v q = derived sq v d d' q := by
  induction q generalizing M N with
  | zero => exact base v
  | succ q ih =>
    rw [← cancel_epi (shift σ d M q),step,derived_step,ih]
end Oka.Grauert.BaseSquare
