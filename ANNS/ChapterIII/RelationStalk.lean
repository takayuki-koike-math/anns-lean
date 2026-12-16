module

public import ANNS.ChapterIII.CoherentDefinition

/-! # ANNS III.1.35. The kernel on stalks, by Proposition II.3.58 -/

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

abbrev stalkOn (R : RingSheaf X) {U : Opens X} (x : U) :=
  stalkFunctor (X := TopCat.of ↥U) (ring R U) x

abbrev columnAt (M : SheafOfModules.{0} R) (s : I → Sec M U) (p : U) :=
  (stalkOn R p).map ((realize R U).map (columns M s))

/-- The categorical comparison at a point of the given open.  We first
move the kernel from the slice to the open via mathlib's equivalence, then
use the exact stalk functor of ANNS II.3.58. -/
def relationStalkIso (s : I → Sec M U) (p : U) :
    (stalkOn R p).obj (Relations M s) ≅ kernel (columnAt M s p) :=
  (stalkOn R p).mapIso (relationKernel s) ≪≫
    kernelStalkIso (X := TopCat.of ↥U) (ring R U) ((realize R U).map (columns M s)) p

theorem relationStalkIso_ι (s : I → Sec M U) (p : U) :
    (relationStalkIso s p).hom ≫ kernel.ι (columnAt M s p) =
      (stalkOn R p).map ((realize R U).map (kernel.ι (columns M s))) := by
  simp only [relationStalkIso, relationKernel, columnAt, stalkOn, kernelStalkIso,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc, PreservesKernel.iso_hom,
    kernelComparison_comp_ι, ← Functor.map_comp]

def relationKernelEquiv (s : I → Sec M U) (p : U) :
    fiber (Relations M s) p ≃ₗ[ringAt (ring R U) p] (columnAt M s p).hom.ker :=
  (relationStalkIso s p ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv

theorem relationKernelEquiv_val (s : I → Sec M U) (p : U) (t : fiber (Relations M s) p) :
    (relationKernelEquiv s p t).val =
      (stalkOn R p).map ((realize R U).map (kernel.ι (columns M s))) t := by
  let e := relationStalkIso s p ≪≫ ModuleCat.kernelIsoKer _
  have he : e.hom ≫ ModuleCat.ofHom (columnAt M s p).hom.ker.subtype =
      (stalkOn R p).map ((realize R U).map (kernel.ι (columns M s))) := by
    simp only [e, Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      relationStalkIso_ι]
  exact congrArg (fun f ↦ f t) he

end ANNS.ChapterIII.Coherence
