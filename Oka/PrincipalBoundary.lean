module

public import Oka.PrincipalDerivedEpi

/-! The long exact sequence for M → M/sM, with the genuine image sM on the left. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Principal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {w y r : Coeff S ⊤}
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)


abbrev power := P T M (pull u.σ ⊤ z)

abbrev rmap (a : M ⟶ N) := ((direct u.σ).rightDerived q).map a

abbrev includePower : Parameter.image u (power u M z) q ⟶ Parameter.image u M q :=
  rmap u (power u M z) q (inc T M (pull u.σ ⊤ z))

def δ : Parameter.image u (fibre u M z) q ⟶ Parameter.image u (power u M z) (q+1) :=
  (longExact (direct u.σ) (exact_sequence T M (pull u.σ ⊤ z))).connecting q

theorem left : ExactPair (includePower u M z q) (res u M z q) :=
  (longExact (direct u.σ) (exact_sequence T M (pull u.σ ⊤ z))).middle q

theorem middle : ExactPair (res u M z q) (δ u M z q) :=
  (longExact (direct u.σ) (exact_sequence T M (pull u.σ ⊤ z))).last q

theorem right : ExactPair (δ u M z q) (includePower u M z (q+1)) :=
  (longExact (direct u.σ) (exact_sequence T M (pull u.σ ⊤ z))).first q

variable (e : w = r * y)

def rowMap (e : w = r * y) :
    sequence T M (pull u.σ ⊤ w) ⟶ sequence T M (pull u.σ ⊤ y) where
  τ₁ := down T M (pull_factor u (e.trans (D.comm r y)))
  τ₂ := 𝟙 M
  τ₃ := reduce T (𝟙 M) (pull_factor u e)
  comm₁₂ := (down_inc _ _ _).trans (Category.comp_id _).symm
  comm₂₃ := (π_reduce T (𝟙 M) (pull_factor u e)).symm

theorem transition_delta :
    transition u e M q ≫ δ u M y q =
      δ u M w q ≫ ((direct u.σ).rightDerived (q+1)).map
        (down T M (pull_factor u (e.trans (D.comm r y)))) :=
  (longExact_natural (rowMap u M e) (direct u.σ)
    (exact_sequence T M _) (exact_sequence T M _) q).symm

end Oka.Grauert.Principal
