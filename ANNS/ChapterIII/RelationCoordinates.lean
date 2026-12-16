module

public import ANNS.ChapterIII.FreeTupleStalk

/-! # ANNS III.1.35–36. The relation module in coordinates at a point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open Slice
open Oka.Transfer (rst Equation)

abbrev restricted (M : SheafOfModules.{0} R) (U : Opens X) :=
  (realize R U).obj (M.over U)

abbrev restrictedSection (M : SheafOfModules.{0} R) (s : Sec M U) :
    Sec (restricted M U) ⊤ :=
  rst M (up (⊤ : Opens U)).hom.le s

abbrev restrictedGerm (M : SheafOfModules.{0} R) (p : U) (s : Sec M U) :=
  germ (restricted M U) (show p ∈ (⊤ : Opens U) from trivial) (restrictedSection M s)

theorem columnAt_basis (s : I → Sec M U) (p : U) (i : I) :
    (columnAt M s p).hom (basisAt R p i) = restrictedGerm M p (s i) := by
  refine (stalkMap_germ (X := TopCat.of ↥U) (ring R U) p
    ((realize R U).map (columns M s)) ⊤ trivial (basis R ⊤ i)).trans ?_
  exact congrArg (germ (restricted M U) (show p ∈ (⊤ : Opens U) from trivial))
    (columns_apply s (up ⊤) i)

variable [Fintype I]

/-- The relation module among the given germs over the stalk on the open subspace. -/
abbrev germRelations (s : I → Sec M U) (p : U) :=
  (combination (A := ringAt (ring R U) p) (fun i ↦ restrictedGerm M p (s i))).ker

theorem columnAt_vector (s : I → Sec M U) (p : U) (a : I → ringAt (ring R U) p) :
    (columnAt M s p).hom (freeStalk R p I a) = ∑ i, a i • restrictedGerm M p (s i) := by
  change (columnAt M s p).hom (∑ i, a i • basisAt R p i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (map_smul _ _ _).trans (congrArg
    (fun y : fiber (restricted M U) p ↦ a i • y) (columnAt_basis s p i))

theorem columnAt_ker (s : I → Sec M U) (p : U) :
    (columnAt M s p).hom.ker.map (freeStalk R p I).symm.toLinearMap =
      germRelations s p := by
  rw [← Submodule.comap_equiv_eq_map_symm]
  ext a
  rw [Submodule.mem_comap,LinearMap.mem_ker,LinearEquiv.coe_coe]
  exact iff_of_eq (congrArg (fun y : fiber (restricted M U) p ↦ y = 0)
    (columnAt_vector s p a))

/-- The stalk of the sheaf of relations is exactly the module of relations among
the germs. This equivalence uses the kernel comparison of II.3.58. -/
def relationCoordinates (s : I → Sec M U) (p : U) :
    fiber (Relations M s) p ≃ₗ[ringAt (ring R U) p] germRelations s p :=
  (relationKernelEquiv s p).trans
    ((freeStalk R p I).symm.ofSubmodules _ _ (columnAt_ker s p))

theorem relationCoordinates_val (s : I → Sec M U) (p : U) (y : fiber (Relations M s) p) :
    freeStalk R p I (relationCoordinates s p y).val =
      (stalkOn R p).map ((realize R U).map (kernel.ι (columns M s))) y := by
  rw [← relationKernelEquiv_val]
  exact (freeStalk R p I).apply_symm_apply _

variable [DecidableEq I]

def relationsOn (s : I → Sec M U) (D : Opens U) :
    Sec (Relations M s) D ≃
      {a : I → Coeff (ring R U) D // Equation M s (up D).hom.le a} :=
  relationSections s (up D)

/-- In the comparison isomorphism, a section goes to the tuple of its coefficient germs. -/
theorem relationCoordinates_germ (s : I → Sec M U) {D : Opens U} {p : U} (h : p ∈ D)
    (t : Sec (Relations M s) D) :
    (relationCoordinates s p (germ (Relations M s) h t)).val =
      fun i ↦ germR (ring R U) h ((relationsOn s D t).val i) := by
  apply (freeStalk R p I).injective
  rw [relationCoordinates_val]
  refine (stalkMap_germ (X := TopCat.of ↥U) (ring R U) p
    ((realize R U).map (kernel.ι (columns M s))) D h t).trans ?_
  refine Eq.trans ?_ (vector_germ (R := R) h (relationsOn s D t).val)
  exact congrArg (germ (FreeOn R U I) h)
    (free_section_decomposition (R.over U) (up D) (kernelInclusion (columns M s) (up D) t))

end ANNS.ChapterIII.Coherence
