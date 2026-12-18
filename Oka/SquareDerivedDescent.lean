module

public import Oka.SquareDerivedSystem

/-! Factor through the epimorphic connecting map by exactness in degree n. -/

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

variable (C : System σ τ η κ n)

def step : im σ (Godement.row d M).X₃ n ⟶ push κ (im τ N (n+1)) :=
  C.arrow (Ringed.quotient η d d' v) ≫ (direct κ).map (shift τ d' N n)

theorem kills :
    ((direct σ).rightDerived n).map (Godement.row d M).g ≫ step v d d' C = 0 := by
  unfold step
  rw [← Category.assoc,C.natural (Ringed.discontinuous η d d' v)
    (Godement.row d M).g (Godement.row d' N).g _ (Ringed.quotient_comm η d d' v),
    Category.assoc,← Functor.map_comp]
  have z : ((direct τ).rightDerived n).map (Godement.row d' N).g ≫ shift τ d' N n = 0 :=
    ((Horseshoe.longExact (direct τ) (Godement.row_exact d' N)).last n).zero
  rw [z,Functor.map_zero,comp_zero]

def lift : im σ M (n+1) ⟶ push κ (im τ N (n+1)) :=
  ((Horseshoe.longExact (direct σ) (Godement.row_exact d M)).last n).exact.desc
    (step v d d' C) (kills v d d' C)

@[reassoc]
theorem lift_eq : shift σ d M n ≫ lift v d d' C =
    C.arrow (Ringed.quotient η d d' v) ≫ (direct κ).map (shift τ d' N n) :=
  ((Horseshoe.longExact (direct σ) (Godement.row_exact d M)).last n).exact.g_desc
    (step v d d' C) (kills v d d' C)
end Oka.Grauert.BaseSquare
