import ANNS.ChapterII.CechComparisonInjectivity
import ANNS.ChapterII.RefinementNotSurjective

open CategoryTheory TopologicalSpace
open ANNS.ChapterII.OrderedCech

noncomputable section
universe u
attribute [local instance] has_ext

variable {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (F : X.Sheaf AddCommGrpCat.{u}) (r s : Refinement U V)

example (n : ℕ) : onH F.obj r n = onH F.obj s n :=
  independent F.obj r s n

example (hu : iSup U = ⊤) (hv : iSup V = ⊤) :
    pullH F.obj 0 r ≫ (comparisonZero F hv).hom = (comparisonZero F hu).hom :=
  comparisonZero_refine F hu hv r

example : definition_3_77 F.obj 0 ≅ AddCommGrpCat.of (Sheaf.H.{u} F 0) :=
  theorem_3_79_zero F

example (hv : iSup V = ⊤) : Function.Injective (pullH F.obj 1 r) :=
  exercise_II_3_i F r hv

example (hu : iSup U = ⊤) : Function.Injective (leg F.obj 1 hu) :=
  exercise_II_3_ii F hu

example : ¬ Function.Surjective (pullH FourPoint.F.obj 1 FourPoint.refinement) :=
  FourPoint.exercise_II_3_iii.2.2
