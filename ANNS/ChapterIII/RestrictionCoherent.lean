module

public import ANNS.ChapterIII.MatrixKernel
public import ANNS.ChapterIII.GenerationEpi
public import Oka.OpenRestriction

/-! # ANNS III.1.39–40. Restrictions and coherence of the relation sheaf -/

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

/-- The explicit restriction used in Oka is the realization of the usual
slice restriction to U. Both objects have the same restriction maps. -/
theorem Coherent.restrict (h : Coherent M) (U : Opens X) :
    Coherent (restricted M U) :=
  (coherent_iff_oka _).mpr (Oka.Stein.Open.coherent U ((coherent_iff_oka _).mp h))

theorem coherent_restricted_ring (h : CoherentRing R) (U : Opens X) :
    CoherentRing (ring R U) :=
  Coherent.restrict h U

theorem coherent_freeOn (h : CoherentRing R) (U : Opens X) (I : Type) [Finite I] :
    Coherent (FreeOn R U I) :=
  ((coherent_free h I).restrict U).of_iso ((realize R U).mapIso (freeOverIso R U I)).symm

theorem Coherent.relationSheaf (h : Coherent M) (hr : CoherentRing R)
    [Finite I] (s : I → Sec M U) : Coherent (Relations M s) :=
  ((coherent_freeOn hr U I).kernel (h.restrict U)
    ((realize R U).map (columns M s))).of_iso (relationKernel s).symm

theorem coherent_free_kernel {J : Type} [Finite I] [Finite J] (h : CoherentRing R)
    (f : SheafOfModules.free (R := R.over U) I ⟶ SheafOfModules.free J) :
    Coherent ((realize R U).obj (kernel f)) :=
  ((coherent_freeOn h U I).kernel (coherent_freeOn h U J)
    ((realize R U).map f)).of_iso (PreservesKernel.iso (realize R U) f).symm

end ANNS.ChapterIII.Coherence

namespace ANNS.ChapterIII
open Coherence

theorem lemma_1_40_coherent {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {U : Opens X} {p q : ℕ} (h : CoherentRing R)
    (A : Matrix (Fin p) (Fin q) (Coeff R U)) :
    Coherent ((Slice.realize R U).obj (kernel (matrixMap R A))) :=
  coherent_free_kernel h _

end ANNS.ChapterIII
