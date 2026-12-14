module

public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! # ANNS II.3.58 and II.3.60: modules over a sheaf of rings

These are direct specializations of the pinned mathlib to the open-cover site
of a topological space. There is no new axiom and no dependency on StacksFrontier.
The stalkwise clauses of II.3.58 and II.3.60 are separate results.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace ANNS.ChapterII
universe u
variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- ANNS II.3.58, the abelian-category assertion (Stacks 01AG). -/
@[instance_reducible] def proposition_3_58_abelian : Abelian (SheafOfModules.{u} R) := inferInstance

/-- ANNS II.3.58, existence of all small limits (Stacks 01AH). -/
theorem proposition_3_58_limits : HasLimitsOfSize.{u,u} (SheafOfModules.{u} R) := inferInstance

/-- ANNS II.3.58, existence of all small colimits (Stacks 01AH). -/
theorem proposition_3_58_colimits : HasColimitsOfSize.{u,u} (SheafOfModules.{u} R) := inferInstance

/-- The sheaf-module category is Grothendieck abelian, with no extra hypothesis on X. -/
theorem sheafModules_grothendieck : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := inferInstance

/-- ANNS II.3.58, enough injectives (Stacks 01DI). -/
theorem proposition_3_58_enoughInjectives : EnoughInjectives (SheafOfModules.{u} R) := inferInstance

/-- Limits of sheaves of modules are computed sectionwise (II.3.58). -/
theorem proposition_3_58_sections_limits (U : Opens X) :
    PreservesLimitsOfSize.{u,u} (SheafOfModules.evaluation.{u} R (Opposite.op U)) := inferInstance

/-- ANNS II.3.60: sections over any open set form a left exact functor (Stacks 0716). -/
theorem proposition_3_60_sections_leftExact (U : Opens X) :
    PreservesFiniteLimits (SheafOfModules.evaluation.{u} R (Opposite.op U)) := inferInstance

end ANNS.ChapterII
