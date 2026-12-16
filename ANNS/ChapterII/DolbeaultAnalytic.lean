module

public import ANNS.ChapterII.DolbeaultBoundary
public import ANNS.ChapterII.DolbeaultStructure

/-! # ANNS Exercise II.1. Abelian-sheaf sequence with the original structure sheaf, quotient and connecting homomorphism, Appendix pp.882–883. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.PlaneDolbeault

open FunctionRegularity SheafModules OrderedCech OrderedCech.Comparison
open scoped ContDiff Manifold
attribute [local instance] has_ext sections_additive
variable (Ω : Opens ℂ)

abbrev abRow := underlyingRow (scalars Ω).sheaf (row Ω)

def analyticRow : ShortComplex (AbSheaf (TopCat.of Ω)) :=
  ShortComplex.mk ((analyticIso Ω).inv ≫ (abRow Ω).f) (abRow Ω).g
    (by rw [Category.assoc,(abRow Ω).zero,comp_zero])

def rowIso : abRow Ω ≅ analyticRow Ω :=
  ShortComplex.isoMk (analyticIso Ω) (Iso.refl _) (Iso.refl _)
    (by simp [analyticRow]) (by simp [analyticRow])

theorem exercise_II_1_ii_analytic : (analyticRow Ω).ShortExact :=
  ShortComplex.shortExact_of_iso (rowIso Ω) (exercise_II_1_ii Ω)

def analyticComparison (n : ℕ) :
    (sheafCohomology (TopCat.of Ω) (scalars Ω).sheaf ⊤ n).obj (O Ω) ≃+
      Hs (analytic Ω) n :=
  Underlying.via (O Ω) (analyticIso Ω) n

def exercise_II_1_iii_analytic : Hs (analytic Ω) 1 ≃+ quotient Ω :=
  (analyticComparison Ω 1).symm.trans (exercise_II_1_iii Ω).toAddEquiv

theorem inverse_analytic (g : (globals Ω).obj (A Ω)) :
    (exercise_II_1_iii_analytic Ω).symm (Submodule.Quotient.mk g) =
      connectingS (exercise_II_1_ii_analytic Ω) 0 (formZero Ω g) := by
  change Sheaf.H.map (analyticIso Ω).hom 1
    ((exercise_II_1_iii_ext Ω).symm (Submodule.Quotient.mk g)) = _
  rw [inverse_ext]
  refine (Sheaf.H.δ_naturality 0 1 rfl (exercise_II_1_ii Ω)
    (exercise_II_1_ii_analytic Ω) (rowIso Ω).hom (formZero Ω g)).symm.trans ?_
  exact congrArg (connectingS (exercise_II_1_ii_analytic Ω) 0) (Comparison.map_id (formZero Ω g))

theorem analytic_higher (n : ℕ) : Subsingleton (Hs (analytic Ω) (n+2)) := by
  let e := (Underlying.compare (O Ω) (n+2)).symm.trans (analyticComparison Ω (n+2))
  let := kernel_higher Ω n
  exact e.surjective.subsingleton

end ANNS.ChapterII.PlaneDolbeault
