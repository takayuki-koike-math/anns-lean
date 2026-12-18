module

public import Oka.FlatFamilyOrder
public import Oka.AdicCutStalk

/-! The sheaf-level comparison for any finite list of global equations on the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {p : Y} {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p)

abbrev res (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) :
    Parameter.image u M q ⟶ Parameter.image u (Q u M l) q :=
  ((direct u.σ).rightDerived q).map (out u M l)

theorem kills (M : SheafOfModules.{0} R) (z : Coeff S ⊤) (hz : z ∈ l) :
    times D (Parameter.image u M q) z ≫ res u q M l = 0 := by
  rw [← derived_times,res,← Functor.map_comp,ideal_kills u M (l := l)
    (Ideal.subset_span hz),Horseshoe.derived_zero]

def comparison (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) :
    Adic.cut D (Parameter.image u M q) l ⟶ Parameter.image u (Q u M l) q :=
  (Adic.lift D _ (res u q M l) (kills u q M)).choose

theorem factor (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) :
    Adic.π D (Parameter.image u M q) l ≫ comparison u q M l = res u q M l :=
  (Adic.lift D _ (res u q M l) (kills u q M)).choose_spec
end Oka.Grauert.ClosedChange
