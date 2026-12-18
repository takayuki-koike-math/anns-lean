module

public import ANNS.ChapterIII.ThickIrreducible

/-! # ANNS III.2.39. Identifying the two actual analytic subgerms of the coordinate cross -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace NodeBranches

open Node Branches

def side (i : Fin 2) : Set J.object.space := J.j ⁻¹' axis i

def line (i : Fin 2) : SetGerm J.object origin := setGerm J.object origin (side i)

theorem side_analytic (i : Fin 2) : AnalyticSubset J.object (side i) :=
  analytic_preimage ((atlas_iff A).mpr (smooth i).analytic) J.inclusionMap

theorem line_analytic (i : Fin 2) : Analytic J.object origin (line i) :=
  analytic_germ (side_analytic i) origin

theorem included (i : Fin 2) : axis i ⊆ J.support := by
  rw [support]
  fin_cases i
  · exact Set.subset_union_left
  exact Set.subset_union_right

theorem side_image (i : Fin 2) : J.j '' side i = axis i := by
  refine Set.Subset.antisymm ?_ (fun p h ↦ ⟨⟨p,included i h⟩,h,rfl⟩)
  rintro _ ⟨p,hp,rfl⟩
  exact hp

theorem ideal (i : Fin 2) :
    germIdeal J.object origin (line i) = Ideal.map (J.germRestrict origin) (branch i) := by
  have h := map_closed J (side i) origin
  rw [side_image,atlas_vanishing] at h
  change Ideal.map _ ((B i).atPoint (0 : H 2)) = _ at h
  rw [axis_ideal] at h
  exact h.symm

theorem kernel_le (i : Fin 2) : RingHom.ker (J.germRestrict origin) ≤ branch i := by
  rw [J.germRestrict_ker]
  change J.atPoint (0 : H 2) ≤ _
  rw [intersection]
  fin_cases i
  · exact inf_le_left
  exact inf_le_right

theorem comap (i : Fin 2) :
    Ideal.comap (J.germRestrict origin) (germIdeal J.object origin (line i)) = branch i := by
  rw [ideal,Ideal.comap_map_of_surjective _ (J.germRestrict_surjective origin),
    ← RingHom.ker_eq_comap_bot,sup_eq_left]
  exact kernel_le i

theorem line_irreducible (i : Fin 2) : Branches.Irreducible J.object origin (line i) := by
  rw [irreducible_iff space (line_analytic i),ideal]
  have := prime i
  exact Ideal.map_isPrime_of_surjective (J.germRestrict_surjective origin) (kernel_le i)

theorem line_le {i j : Fin 2} (e : line i ≤ line j) : i = j := by
  by_contra hn
  have h := Ideal.comap_mono (f := J.germRestrict origin) (germ_antitone _ e)
  rw [comap,comap] at h
  exact other (Ne.symm hn) (h (Ideal.subset_span (Set.mem_singleton _)))

end NodeBranches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
