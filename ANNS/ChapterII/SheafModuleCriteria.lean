module

public import ANNS.ChapterII.SheafModuleStalkExactness
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.Topology.Sheaves.LocallySurjective

/-! # II.3.58 and II.3.60: kernel/image/cokernel comparisons and local lifting

The comparisons are isomorphisms of modules over the actual stalk ring.
Epimorphy is equivalent to local liftings, with the neighborhood and its
inclusion explicitly recorded. No global surjectivity of sections is inferred.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules
universe u
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {F G : SheafOfModules.{u} R} (f : F ⟶ G)

local instance evaluation_additive (U : Opens X) : (SheafOfModules.evaluation R (op U)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

def kernelStalkIso (x : X) :
    (stalkFunctor R x).obj (kernel f) ≅ kernel ((stalkFunctor R x).map f) :=
  PreservesKernel.iso (stalkFunctor R x) f

def cokernelStalkIso (x : X) :
    (stalkFunctor R x).obj (cokernel f) ≅ cokernel ((stalkFunctor R x).map f) :=
  PreservesCokernel.iso (stalkFunctor R x) f

def imageStalkIso (x : X) :
    (stalkFunctor R x).obj (Abelian.image f) ≅ Abelian.image ((stalkFunctor R x).map f) :=
  Abelian.PreservesImage.iso (stalkFunctor R x) f

/-- Kernels are already computed on sections, before taking stalks. -/
def kernelSectionsIso (U : Opens X) :
    (SheafOfModules.evaluation R (op U)).obj (kernel f) ≅
      kernel ((SheafOfModules.evaluation R (op U)).map f) :=
  PreservesKernel.iso (SheafOfModules.evaluation R (op U)) f

theorem mono_iff_sections_injective :
    Mono f ↔ ∀ U : Opens X,Function.Injective (f.val.app (op U)) := by
  rw [mono_iff_injective_stalkMap]
  exact TopCat.Presheaf.app_injective_iff_stalkFunctor_map_injective
    (F := (toTopSheaf R).obj F) ((PresheafOfModules.toPresheaf R.obj).map f.val)

theorem epi_iff_locallySurjective :
    Epi f ↔ PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X) f.val :=
  (epi_iff_surjective_stalkMap f).trans
    (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks
      ((PresheafOfModules.toPresheaf R.obj).map f.val)).symm

/-- ANNS II.3.60: every section has a lift after shrinking about a given point. -/
theorem epi_iff_local_lifting :
    Epi f ↔ ∀ (U : Opens X) (s : G.val.obj (op U)) (x : X),x ∈ U →
      ∃ (V : Opens X) (hVU : V ≤ U),
        (∃ t : F.val.obj (op V),f.val.app (op V) t=G.val.map (homOfLE hVU).op s) ∧ x ∈ V := by
  rw [epi_iff_locallySurjective]
  exact TopCat.Presheaf.isLocallySurjective_iff ((PresheafOfModules.toPresheaf R.obj).map f.val)

/-- A usable form of local lifting, without a class-valued surjectivity premise. -/
theorem local_lift_of_epi [Epi f] (U : Opens X) (s : G.val.obj (op U)) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (hVU : V ≤ U) (t : F.val.obj (op V)),
      x ∈ V ∧ f.val.app (op V) t=G.val.map (homOfLE hVU).op s := by
  obtain ⟨V,hVU,⟨t,ht⟩,hxV⟩ := (epi_iff_local_lifting R f).mp inferInstance U s x hx
  exact ⟨V,hVU,t,hxV,ht⟩

end ANNS.ChapterII.SheafModules
