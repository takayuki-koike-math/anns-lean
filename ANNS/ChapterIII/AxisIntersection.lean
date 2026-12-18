module

public import ANNS.ChapterIII.AxisPrime

/-! # ANNS III.2.31(iii). The intersection of the coordinate primes, reducedness and singularity -/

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

namespace Node

open Atlas


theorem intersection : J.atPoint (0:H 2) = branch 0 ⊓ branch 1 := by
  rw [node_ideal]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact ⟨Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)⟩
  intro s hs
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hs.1
  have hu := ((prime 1).mem_or_mem hs.2).resolve_left (other (by decide : (0:Fin 2) ≠ 1))
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hu
  exact Ideal.mem_span_singleton.mpr ⟨v,(mul_assoc _ _ _).symm⟩

theorem radical_zero : (J.atPoint (0:H 2)).IsRadical := by
  rw [intersection]
  exact (prime 0).isRadical.inf (prime 1).isRadical

abbrev part (i : Fin 2) : LocalRing J.object origin := J.germRestrict origin (parameter 0 i)

theorem part_ne (i : Fin 2) : part i ≠ 0 := by
  intro he
  have ht : parameter 0 i ∈ J.atPoint (0:H 2) := (J.germRestrict_ker origin).le he
  rw [intersection] at ht
  by_cases hi : i = 0
  · exact other (show i ≠ 1 by omega) ht.2
  exact other hi ht.1

theorem part_mul : part 0 * part 1 = 0 := by
  refine (map_mul (J.germRestrict origin) (parameter 0 0) (parameter 0 1)).symm.trans
    (RingHom.mem_ker.mp ((J.germRestrict_ker origin).ge ?_))
  change parameter 0 0 * parameter 0 1 ∈ J.atPoint (0:H 2)
  rw [node_ideal]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem singular : SingularAt J.object origin := by
  rintro ⟨n,h⟩
  obtain ⟨a,_⟩ := h.patch
  let := a.domain
  exact (mul_ne_zero (part_ne 0) (part_ne 1)) part_mul

end Node

end ANNS.ChapterIII.ComplexGeometry
