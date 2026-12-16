module

public import Oka.ParameterAction
public import Oka.DerivedWindow

/-! The canonical comparison from the quotient of a derived direct image to the direct image of a quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
variable (M) (z : Coeff S ⊤) (q : ℕ)


abbrev modBy (T : Thickening R A) (M : SheafOfModules.{0} R) (s : Coeff R ⊤) :=
  cokernel (times T M s)

abbrev ann (T : Thickening R A) (M : SheafOfModules.{0} R) (s : Coeff R ⊤) :=
  kernel (times T M s)

abbrev fibre := modBy T M (pull u.σ ⊤ z)

abbrev proj : M ⟶ fibre u M z := cokernel.π (times T M (pull u.σ ⊤ z))

abbrev Regular := Mono (times T M (pull u.σ ⊤ z))

abbrev row := ShortComplex.mk (times T M (pull u.σ ⊤ z)) (proj u M z)
  (cokernel.condition _)

theorem exact_row (h : Regular u M z) : (row u M z).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) h
    (inferInstanceAs (Epi (cokernel.π (times T M (pull u.σ ⊤ z)))))

abbrev res : image u M q ⟶ image u (fibre u M z) q :=
  ((direct u.σ).rightDerived q).map (proj u M z)

theorem times_res : times D (image u M q) z ≫ res u M z q = 0 := by
  rw [← derived_times,res,← Functor.map_comp,proj,cokernel.condition,Horseshoe.derived_zero]

def comparison : modBy D (image u M q) z ⟶ image u (fibre u M z) q :=
  cokernel.desc _ _ (times_res u M z q)

@[reassoc (attr := simp)]
theorem π_comparison :
    cokernel.π (times D (image u M q) z) ≫ comparison u M z q = res u M z q :=
  cokernel.π_desc _ _ _

end Oka.Grauert.Parameter
