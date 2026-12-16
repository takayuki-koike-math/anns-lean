module

public import Oka.PrincipalBoundary

/-! Multiplication on a large power factors through the inclusion and quotient maps in each cohomological degree. -/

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


abbrev raiseMap (e : w = r*y) :
    Parameter.image u (power u M r) q ⟶ Parameter.image u (power u M w) q :=
  ((direct u.σ).rightDerived q).map (up T M (pull_factor u e))

abbrev coverMap : Parameter.image u M q ⟶ Parameter.image u (power u M z) q :=
  ((direct u.σ).rightDerived q).map (onto T M (pull u.σ ⊤ z))

theorem raise_include (e : w = r*y) :
    raiseMap u M q e ≫ includePower u M w q =
      includePower u M r q ≫ times D (Parameter.image u M q) y := by
  rw [← derived_times,includePower,includePower,rmap,rmap,raiseMap,
    ← Functor.map_comp,← Functor.map_comp,up_inc]

theorem raise_kill (e : w = r*y) :
    raiseMap u M q e ≫ includePower u M w q ≫ coverMap u M r q =
      times D (Parameter.image u (power u M r) q) w := by
  rw [← Category.assoc,raise_include,← derived_times,← derived_times,includePower,rmap,
    coverMap,← Functor.map_comp,← Functor.map_comp,← Parameter.natural,Category.assoc,inc_onto,
    ← times_mul,T.comm,← pull_factor u e]

variable {v l : Coeff S ⊤}

theorem raise_lower (e : w = r*y) (h : w = v*l) (d : y = z*l) :
    raiseMap u M q e ≫ ((direct u.σ).rightDerived q).map
      (down T M (pull_factor u (h.trans (D.comm v l)))) =
    times D (Parameter.image u (power u M r) q) z ≫ includePower u M r q ≫
      coverMap u M l q := by
  rw [← derived_times,includePower,rmap,coverMap,raiseMap,
    ← Functor.map_comp,← Functor.map_comp,← Functor.map_comp]
  apply congrArg
  rw [← cancel_mono (inc T M (pull u.σ ⊤ l)),Category.assoc,down_inc,
    up_inc,Category.assoc,Category.assoc,onto_inc,pull_factor u d,times_mul]
  rw [← Category.assoc,← Category.assoc,Parameter.natural]

end Oka.Grauert.Principal
