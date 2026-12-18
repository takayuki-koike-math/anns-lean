module

public import ANNS.ChapterIII.GlobalEquations

/-! # ANNS III.2.31. Zero equations recover a complex locally ringed space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace DefiningIdeal

variable (J : DefiningIdeal R)

def zero (R : LocRingSpC) := generated (R := R) (fun _ : Fin 0 ↦ 0)

theorem zero_coherent (h : CoherentRing (structureSheaf R)) : (zero R).IsCoherent :=
  generated_coherent _ h

theorem zero_atPoint (p : R.space) : (zero R).atPoint p = ⊥ := by
  rw [zero,generated_germs,Set.range_eq_empty,Ideal.span_empty]

theorem zero_onOpen (s : Sections R.space U) : s ∈ (zero R).onOpen U ↔ s = 0 := by
  rw [onOpen_iff]
  simp only [zero_atPoint,Ideal.mem_bot]
  refine ⟨fun h ↦ ?_,fun h p ↦ ?_⟩
  · exact TopCat.Presheaf.section_ext R.space.sheaf U s 0 fun x hx ↦
      (h ⟨x,hx⟩).trans (map_zero (R.space.presheaf.germ U x hx).hom).symm
  · rw [h]; exact map_zero (R.space.presheaf.germ _ _ _).hom

theorem id_presentation (R : LocRingSpC) : ClosedEmbedding.Presentation (𝟙 R) := by
  refine ⟨Topology.IsClosedEmbedding.id,?_⟩
  intro V s x hx
  exact ⟨V,le_rfl,hx,_,rfl⟩

def zeroIso (R : LocRingSpC) : R ≅ (zero R).object :=
  (zero R).identify (id_presentation R) (fun _ s ↦ (zero_onOpen s).symm)

theorem zeroIso_comp (R : LocRingSpC) :
    (zeroIso R).hom ≫ (zero R).inclusionMap = 𝟙 R :=
  (zero R).identify_comp (id_presentation R) _

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
