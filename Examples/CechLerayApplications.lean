import ANNS.ChapterII.CechLerayRefinement
import ANNS.ChapterII.CechGlobalComparison
import ANNS.ChapterII.CechFirstGlobal

open CategoryTheory TopologicalSpace ANNS.ChapterII OrderedCech OrderedCech.Comparison
noncomputable section
attribute [local instance] has_ext
universe u

variable {X : TopCat.{u}} {F : AbSheaf X} {ι κ : Type u}
    {U : ι → Opens X} {V : κ → Opens X}

-- No acyclicity of the finer cover is needed in Exercise II.3(v).
example (h : Leray F U) (hv : iSup V = ⊤) (r : Refinement U V) (n : ℕ) :
    Function.Injective (pullH F.obj n r) := exercise_II_3_v r h hv n

example (h : Leray F U) (k : Leray F V) (r : Refinement U V) (n : ℕ) :
    IsIso (pullH F.obj n r) := leray_refinement_iso r h k n

example (F : AbSheaf X) : IsIso (globalMap F 1) := global_degree_one_iso F

-- Any two Leray covers compute precisely the same sheaf cohomology.
example (h : Leray F U) (k : Leray F V) (n : ℕ) :
    group F.obj n U ≅ group F.obj n V := lerayIso h n ≪≫ (lerayIso k n).symm

example [T2Space X] [ParacompactSpace X] (h : Leray F U) (n : ℕ) :
    group F.obj n U ≅ Global F n := lerayIso h n ≪≫ (globalIso F n).symm
