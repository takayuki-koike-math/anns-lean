module

public import ANNS.ChapterIII.RestrictionCoherent
public import ANNS.ChapterII.RingedFree
public import Oka.OpenCoherenceCover

/-! # ANNS III.2.16. Descent along the actual trivializing cover, including varying finite ranks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Oka.SiteSections Slice

theorem coherent_of_cover {R : RingSheaf X} {M : SheafOfModules.{0} R}
    (h : ∀ p : X, ∃ U : Opens X, p ∈ U ∧ Coherent (restricted M U)) :
    Coherent M := by
  apply (coherent_iff_oka M).mpr
  apply Oka.Grauert.Locality.coherent_of_cover
  intro p
  obtain ⟨U,hp,hU⟩ := h p
  exact ⟨U,hp,(coherent_iff_oka (restricted M U)).mp hU⟩

variable {S : RingedSpace.{0}} {M N : Modules.Mod S}

theorem coherent_of_finite_locally_free (hr : CoherentRing (Modules.ring S))
    (h : Modules.FiniteLocallyFree M) : Coherent M := by
  obtain ⟨q,hq,hf⟩ := h
  have H : iSup q.X = ⊤ := (Opens.coversTop_iff _ _).mp q.coversTop
  apply coherent_of_cover
  intro x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup q.X by rw [H]; trivial)
  have := (hf.isFiniteType i).finite
  refine ⟨q.X i,hi,?_⟩
  exact (coherent_freeOn hr (q.X i) (q.generators i).I).of_iso
    ((realize (Modules.ring S) (q.X i)).mapIso (Modules.localBasis q i).symm)

theorem Coherent.image (h : Coherent M) (k : Coherent N) (f : M ⟶ N) :
    Coherent (Abelian.image f) :=
  k.kernel (k.cokernel f h.1) (cokernel.π f)

end ANNS.ChapterIII.Coherence
