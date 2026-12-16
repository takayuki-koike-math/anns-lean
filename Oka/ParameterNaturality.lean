module

public import Oka.ParameterTransition
public import Oka.DerivedNaturality

/-! The connecting morphism commutes with reducing the order of a parameter. On the target the map is multiplication by the removed factor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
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


variable {z y r : Coeff S ⊤} (a : M ⟶ N) (e : z = r*y)

def rowMap : row u M z ⟶ row u N y where
  τ₁ := times T M (pull u.σ ⊤ r) ≫ a
  τ₂ := a
  τ₃ := reduce T a (pull_factor u e)
  comm₁₂ := by
    change (times T M (pull u.σ ⊤ r) ≫ a) ≫ times T N (pull u.σ ⊤ y) =
      times T M (pull u.σ ⊤ z) ≫ a
    rw [pull_factor u e,times_mul,Category.assoc,Category.assoc,natural T (pull u.σ ⊤ y)]
  comm₂₃ := (π_reduce T a (pull_factor u e)).symm

theorem natural_connecting (q : ℕ) (h : Regular u M z) (k : Regular u N y) :
    connecting u M z q h ≫ times D (image u M (q+1)) r ≫
        ((direct u.σ).rightDerived (q+1)).map a =
      ((direct u.σ).rightDerived q).map (reduce T a (pull_factor u e)) ≫
        connecting u N y q k := by
  rw [← derived_times,← Functor.map_comp]
  exact longExact_natural (rowMap u a e) (direct u.σ)
    (exact_row u M z h) (exact_row u N y k) q

def transition (M : SheafOfModules.{0} R) (q : ℕ) :
    image u (fibre u M z) q ⟶ image u (fibre u M y) q :=
  ((direct u.σ).rightDerived q).map (reduce T (𝟙 M) (pull_factor u e))

theorem transition_connecting (q : ℕ) (h : Regular u M z) (k : Regular u M y) :
    transition u e M q ≫ connecting u M y q k =
      connecting u M z q h ≫ times D (image u M (q+1)) r := by
  have w := natural_connecting u (𝟙 M) e q h k
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at w
  exact w.symm

theorem transition_comparison (M : SheafOfModules.{0} R) (q : ℕ) :
    comparison u M z q ≫ transition u e M q =
      reduce D (𝟙 (image u M q)) e ≫ comparison u M y q := by
  have w := natural_comparison u (𝟙 M) e q
  rw [CategoryTheory.Functor.map_id] at w
  exact w.symm

end Oka.Grauert.Parameter
