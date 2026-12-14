module

public import ANNS.ChapterII.SheafModuleCriteria
public import Mathlib.Topology.Sheaves.Flasque

/-! # II.3.62(i): flabby modules and exactness of sections

The underlying abelian-group sheaf is flabby exactly when every restriction of
module sections is surjective. For a short exact sequence with flabby kernel,
sections are short exact on every open. Quotients of two flabby sheaves are
flabby. These are ingredients for II.3.63(i), not its derived-acyclicity conclusion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules
universe u
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- ANNS's flabby (flasque) condition, using the actual restriction maps. -/
abbrev IsFlabby (F : SheafOfModules.{u} R) : Prop :=
  TopCat.Sheaf.IsFlasque ((toTopSheaf R).obj F)

theorem isFlabby_iff_restrictions_surjective (F : SheafOfModules.{u} R) :
    IsFlabby R F ↔ ∀ (U V : Opens X) (h : V ≤ U),Function.Surjective (F.val.map (homOfLE h).op) := by
  constructor
  · intro h U V hVU
    have : TopCat.Presheaf.IsFlasque F.val.presheaf := h
    exact (AddCommGrpCat.epi_iff_surjective (F.val.presheaf.map (homOfLE hVU).op)).mp inferInstance
  · intro h
    refine ⟨?_⟩
    intro U V i
    exact (AddCommGrpCat.epi_iff_surjective (F.val.presheaf.map i)).mpr
      (h U.unop V.unop (leOfHom i.unop))

theorem sections_surjective_of_flabby_kernel (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) [IsFlabby R S.X₁] (U : Opens X) :
    Function.Surjective (S.g.val.app (op U)) := by
  have hs : (S.map (toTopSheaf R)).ShortExact := hS.map_of_exact (toTopSheaf R)
  have : TopCat.Sheaf.IsFlasque (S.map (toTopSheaf R)).X₁ := ‹IsFlabby R S.X₁›
  exact (AddCommGrpCat.epi_iff_surjective _).mp (TopCat.Sheaf.IsFlasque.epi_of_shortExact hs)

theorem isFlabby_of_shortExact (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) [IsFlabby R S.X₁] [IsFlabby R S.X₂] : IsFlabby R S.X₃ := by
  have : TopCat.Sheaf.IsFlasque (S.map (toTopSheaf R)).X₁ := ‹IsFlabby R S.X₁›
  have : TopCat.Sheaf.IsFlasque (S.map (toTopSheaf R)).X₂ := ‹IsFlabby R S.X₂›
  exact TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (hS.map_of_exact (toTopSheaf R))

local instance flabby_evaluation_additive (U : Opens X) : (SheafOfModules.evaluation R (op U)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

theorem sections_shortExact_of_flabby_kernel (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) [IsFlabby R S.X₁] (U : Opens X) :
    (S.map (SheafOfModules.evaluation R (op U))).ShortExact := by
  have he : Epi ((SheafOfModules.evaluation R (op U)).map S.g) :=
    (ModuleCat.epi_iff_surjective _).mpr (sections_surjective_of_flabby_kernel R S hS U)
  have hmap := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (SheafOfModules.evaluation R (op U))).mp inferInstance S hS
  exact ShortComplex.ShortExact.mk' hmap.1 hmap.2 he

end ANNS.ChapterII.SheafModules
