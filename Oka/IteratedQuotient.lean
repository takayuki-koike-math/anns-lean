module

public import Oka.ParameterTransition
public import Oka.ParameterSupport

/-! Simplifying an iterated quotient and factoring multiplication through the transition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Truncation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Parameter
variable (T) (M : SheafOfModules.{0} R)
variable {s t w : Coeff R ⊤} (e : s = w*t)


def secondQuotient : modBy T (modBy T M s) t ⟶ modBy T M t :=
  cokernel.desc (times T (modBy T M s) t) (reduce T (𝟙 M) e) (by
    rw [← cancel_epi (cokernel.π (times T M s)),← Category.assoc,← Parameter.natural,
      Category.assoc,π_reduce,Category.id_comp,cokernel.condition,comp_zero])

theorem π_second :
    cokernel.π (times T (modBy T M s) t) ≫ secondQuotient T M e = reduce T (𝟙 M) e :=
  cokernel.π_desc _ _ _

instance iso_second : IsIso (secondQuotient T M e) := by
  let d := reduce T (cokernel.π (times T M s)) (one_mul t).symm
  refine ⟨d,?_,?_⟩
  · rw [← cancel_epi (cokernel.π (times T (modBy T M s) t)),
      ← cancel_epi (cokernel.π (times T M s)),← Category.assoc _ (secondQuotient T M e),
      π_second,π_reduce_assoc,Category.id_comp,Category.comp_id]
    exact π_reduce T _ _
  · rw [← cancel_epi (cokernel.π (times T M t))]
    unfold d
    rw [π_reduce_assoc,π_second,π_reduce,Category.id_comp,Category.comp_id]

def multiply : modBy T M t ⟶ modBy T M s :=
  cokernel.desc (times T M t) (times T M w ≫ cokernel.π (times T M s)) (by
    rw [← Category.assoc,← times_mul,T.comm t w,← e,cokernel.condition])

theorem π_multiply :
    cokernel.π (times T M t) ≫ multiply T M e =
      times T M w ≫ cokernel.π (times T M s) := cokernel.π_desc _ _ _

theorem factor :
    reduce T (𝟙 M) e ≫ multiply T M e = times T (modBy T M s) w := by
  rw [← cancel_epi (cokernel.π (times T M s)),π_reduce_assoc,Category.id_comp,π_multiply,
    Parameter.natural]

end Oka.Grauert.Truncation
