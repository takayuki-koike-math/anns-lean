module

public import Oka.SquareTraceDefinition

/-! Evaluate the degree-zero arrow on local sections and on the fibre. -/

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

def sectionMap (U : Opens Y) : Sec (push σ M) U →+ Sec (push τ N) (pre k U) :=
  (upstairs κ _ U).toAddMonoidHom.comp (action (plain sq v) U).toAddMonoidHom

theorem sections (hu : k p ∈ U) (x : Sec (push σ M) U) :
    aa (coefficients sq v p) ⊤ (ProperBase.restrict σ (k p) M hu x) =
      ProperBase.restrict τ p N (show p ∈ pre k U from hu) (sectionMap sq v U x) :=
  TraceOver.restricted h (TraceOver.forget η v) (sends sq p) (contained (k p) f hu)
    (upstairs σ M U x) (contained p g (show p ∈ pre k U from hu)) (inc sq U)

theorem zero_section (hu : k p ∈ U) (x : Sec (push σ M) U) :
    onStalk sq v d d' c c' p 0
      (morph c (k p) (Grauert.zeroth σ M).inv (germ c _ hu x)) =
    morph c' p (Grauert.zeroth τ N).inv
      (germ c' _ (show p ∈ pre k U from hu) (sectionMap sq v U x)) := by
  have e : (Grauert.zeroth σ M).inv ≫ derived sq v d d' 0 =
      plain sq v ≫ (direct κ).map (Grauert.zeroth τ N).inv := by
    rw [derived_zero,zero,Iso.inv_hom_id_assoc]
  unfold onStalk
  rw [Ringed.natural κ c c' p (plain sq v) _ _ _ e,Ringed.on_germ]
  rfl
end Oka.Grauert.BaseSquare
